import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.EndPrimitive

/-!
# The cohomology of the core from three analytic facts

The cohomological facts behind the deformation space follow, by algebra on the cover, from three
others: a cocycle of the group without classes is a coboundary, a closed two-cochain that
vanishes on the ends is the coboundary of a cochain without classes, and closed two-cochains are
exact in each strip.

## Main results

* `Canon.IsCoreCover.exists_coboundary_eq_of_cocycle_exact`
* `Canon.IsCoreCover.exists_cuspClass_eq_of_endVanishing`
* `Canon.IsCoreCover.exists_coboundary_eq_of_loop_of_endVanishing`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3 CoreCover

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ} {m l : ι → Γ} {τ : ι → ℂ}

namespace CoreCover

/-- The coboundary of a coboundary vanishes in degree two. -/
theorem coboundary_coboundary (x : (Fin 2 → Γ × V) → Sl2) :
    coboundary g h c r 2 (coboundary g h c r 1 x) = 0 := by
  funext s
  by_cases hs : Meets g h c r s
  · have h3 : ∀ i j k : Fin 4, Meets g h c r ![s i, s j, s k] := fun i j k => by
      convert hs.comp ![i, j, k] using 1
      funext a
      fin_cases a <;> rfl
    rw [coboundary_two_apply _ hs, coboundary_one_apply _ (h3 _ _ _),
      coboundary_one_apply _ (h3 _ _ _), coboundary_one_apply _ (h3 _ _ _),
      coboundary_one_apply _ (h3 _ _ _)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
    abel
  · simp [coboundary, hs]

end CoreCover

namespace IsCoreCover

variable (hC : IsCoreCover Γ g h c r) (hD : IsCuspData Γ g h m l τ)
include hC hD

/-- A closed cochain without classes is exact, if every cocycle of the group without classes
is. -/
theorem exists_coboundary_eq_of_cocycle_exact [Finite ι]
    (hexact : ∀ κ : Γ → Sl2, (∀ γ δ : Γ, κ (γ * δ) = κ γ + Sl2.adjoint γ.1 (κ δ)) →
      (∀ i, Sl2.frameAdjoint (g i) (κ (m i)) 2 = 0) →
        ∃ C : Sl2, ∀ γ : Γ, κ γ = C - Sl2.adjoint γ.1 C)
    {x₀ : ι → Γ × V} {P : ι → List (Γ × V)}
    (hP : ∀ i, IsEndPath g h c r i (x₀ i) (m i * (x₀ i).1, (x₀ i).2) (P i))
    {x : (Fin 2 → Γ × V) → Sl2} (hx : x ∈ cochains g h c r 1)
    (hd : coboundary g h c r 1 x = 0)
    (hz : ∀ i, cuspClass (g i) x (pathWord (P i)) = 0) :
    ∃ b ∈ cochains g h c r 0, coboundary g h c r 0 b = x := by
  classical
  have := isOpenEmbedding_toEuclidean.locallyPathConnectedSpace
  have := hC.simplyConnectedSpace_coreRegion hD.height_pos
  obtain ⟨b, hb⟩ := exists_primitive hD.isOpen_coreRegion (fun p => isOpen_cell hD p)
    hC.isPreconnected_cell (fun p => inter_subset_right) hC.coreRegion_subset_iUnion_cell
    (fun p q => Multiplicative.ofAdd (x ![p, q]))
    (fun p q k ⟨z, ⟨hp, hq⟩, hk⟩ => by
      have hs : Meets g h c r ![p, q, k] :=
        ⟨z, mem_iInter.2 fun j => by fin_cases j <;> assumption⟩
      have h1 := congrFun hd ![p, q, k]
      rw [coboundary_one_apply _ hs] at h1
      simp at h1
      rw [← ofAdd_add]
      refine congrArg _ (sub_eq_zero.1 ?_)
      rw [← h1]
      abel)
  set f : Γ × V → Sl2 := fun p => -(b p).toAdd
  have hf : ∀ p q, (cell g h c r p ∩ cell g h c r q).Nonempty → x ![p, q] = f q - f p :=
    fun p q hpq => by
      have h1 := congrArg Multiplicative.toAdd (hb p q hpq)
      simp only [toAdd_ofAdd, toAdd_mul, toAdd_inv] at h1
      rw [h1]
      simp only [f]
      abel
  have hne : ∀ (γ : Γ) (p : Γ × V), (cell g h c r p).Nonempty →
      (cell g h c r (γ * p.1, p.2)).Nonempty := fun γ p ⟨z, hz⟩ =>
    ⟨γ • z, (smul_mem_cell_iff γ p).2 hz⟩
  -- the holonomy of the primitive
  have hconst : ∀ γ : Γ, ∀ p q : Γ × V, (cell g h c r p).Nonempty → (cell g h c r q).Nonempty →
      f (γ * p.1, p.2) - Sl2.adjoint γ.1 (f p) = f (γ * q.1, q.2) - Sl2.adjoint γ.1 (f q) := by
    intro γ p q hp hq
    refine eq_of_forall_meet
      (hC.isPathConnected_coreRegion hD.height_pos).isConnected.isPreconnected
      (fun j => isOpen_cell hD j) hC.coreRegion_subset_iUnion_cell
      (fun j => f (γ * j.1, j.2) - Sl2.adjoint γ.1 (f j)) (fun u v huv => ?_)
      (hp.mono fun z hz => ⟨hz, hz.2⟩) (hq.mono fun z hz => ⟨hz, hz.2⟩)
    obtain ⟨z, hzu, hzv⟩ := huv
    have h1 := hf _ _ ⟨γ • z, (smul_mem_cell_iff γ u).2 hzu, (smul_mem_cell_iff γ v).2 hzv⟩
    rw [show (![(γ * u.1, u.2), (γ * v.1, v.2)] : Fin 2 → Γ × V) = translate γ ![u, v] from
      funext fun j => by fin_cases j <;> rfl, hx.2, hf u v ⟨z, hzu, hzv⟩, map_sub] at h1
    rw [← sub_eq_zero] at h1 ⊢
    rw [← h1]
    abel
  by_cases hcore : ∃ p : Γ × V, (cell g h c r p).Nonempty
  swap
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    funext s
    rw [map_zero, Pi.zero_apply, hx.1 s fun hs => hcore ⟨s 0, hs.mono fun z hz =>
      mem_iInter.1 hz 0⟩]
  obtain ⟨p₀, hp₀⟩ := hcore
  set κ : Γ → Sl2 := fun γ => f (γ * p₀.1, p₀.2) - Sl2.adjoint γ.1 (f p₀)
  obtain ⟨C, hC'⟩ := hexact κ (fun γ δ => by
    have h1 := hconst γ (δ * p₀.1, p₀.2) p₀ (hne δ p₀ hp₀) hp₀
    simp only [κ, map_sub, Subgroup.coe_mul, Sl2.adjoint_mul, mul_assoc]
    rw [← h1]
    abel) fun i => by
    have hpath := edgeSum_pathWord_eq_sub (e := x) (f := f) (fun p q hpq => hf p q
      ((endMeets_pair_iff.1 hpq).mono fun z hz => hz.1)) (hP i)
    have hx0 : (cell g h c r (x₀ i)).Nonempty := by
      obtain ⟨hc, hh, -⟩ := hP i
      match hPi : P i, hc, hh with
      | [], _, hh => simp at hh
      | [p], _, _ =>
        have h1 := hP i
        rw [hPi] at h1
        obtain ⟨z, hz, -⟩ := h1.endMeets_head fun hxx => by
          have h1 := (mul_eq_right.1 (congrArg Prod.fst hxx).symm : m i = 1)
          have h2 : m i ^ (1 : ℤ) * l i ^ (0 : ℤ) = m i ^ (0 : ℤ) * l i ^ (0 : ℤ) := by simp [h1]
          exact one_ne_zero (hD.lattice_injective i h2).1
        exact ⟨z, mem_iInter.1 hz 0⟩
      | p :: q :: L, hc, hh =>
        obtain rfl : p = x₀ i := by simpa using hh
        obtain ⟨z, ⟨hzp, -⟩, -⟩ := (List.isChain_cons_cons.1 hc).1
        exact ⟨z, hzp⟩
    have h0 := hconst (m i) (x₀ i) p₀ hx0 hp₀
    have h2 := hz i
    rw [cuspClass, hpath, ← Sl2.frameAdjoint, map_sub, PiLp.sub_apply] at h2
    show Sl2.frameAdjoint (g i) (f (m i * p₀.1, p₀.2) - Sl2.adjoint (m i).1 (f p₀)) 2 = 0
    have hm2 : Sl2.frameAdjoint (g i) (Sl2.adjoint (m i).1 (f (x₀ i))) 2 =
        Sl2.frameAdjoint (g i) (f (x₀ i)) 2 := by
      simpa using hD.frameAdjoint_lattice_two i 1 0 (f (x₀ i))
    rw [← h0, map_sub, PiLp.sub_apply, hm2, h2]
  set b₀ : (Fin 1 → Γ × V) → Sl2 := fun s => if Meets g h c r s then f (s 0) - C else 0
  refine ⟨b₀, ⟨fun s hs => if_neg hs, fun γ s => ?_⟩, funext fun s => ?_⟩
  · by_cases hs : Meets g h c r s
    · have hs0 : (cell g h c r (s 0)).Nonempty := hs.mono fun z hz => mem_iInter.1 hz 0
      simp only [b₀, if_pos hs, if_pos ((meets_translate_iff γ s).2 hs), map_sub]
      have h1 := hconst γ (s 0) p₀ hs0 hp₀
      have h2 : f (γ * (s 0).1, (s 0).2) - Sl2.adjoint γ.1 (f (s 0)) =
          C - Sl2.adjoint γ.1 C := h1.trans (hC' γ)
      show f (γ * (s 0).1, (s 0).2) - C = _
      rw [← sub_eq_zero] at h2 ⊢
      rw [← h2]
      abel
    · simp [b₀, if_neg hs, if_neg (mt (meets_translate_iff γ s).1 hs)]
  · by_cases hs : Meets g h c r s
    · have h2 : s = ![s 0, s 1] := funext fun j => by fin_cases j <;> rfl
      obtain ⟨z, hz⟩ := hs
      have hz0 : ∀ j, Meets g h c r (s ∘ ![j]) := fun j => Meets.comp ⟨z, hz⟩ ![j]
      have h1 := hf (s 0) (s 1) ⟨z, mem_iInter.1 hz 0, mem_iInter.1 hz 1⟩
      rw [← h2] at h1
      have e0 : s ∘ (0 : Fin 2).succAbove = s ∘ ![1] := funext fun j => by fin_cases j; rfl
      have e1 : s ∘ (1 : Fin 2).succAbove = s ∘ ![0] := funext fun j => by fin_cases j; rfl
      show (if Meets g h c r s then _ else (0 : Sl2)) = _
      rw [if_pos ⟨z, hz⟩, Fin.sum_univ_two, e0, e1, h1]
      simp [b₀, if_pos (hz0 0), if_pos (hz0 1)]
    · rw [hx.1 s hs]
      simp [coboundary, hs]

/-- The classes take all values, if a closed two-cochain that vanishes on the ends is the
coboundary of a cochain without classes. -/
theorem exists_cuspClass_eq_of_endVanishing
    {x₀ : ι → Γ × V} {P : ι → List (Γ × V)}
    (hP : ∀ i, IsEndPath g h c r i (x₀ i) (m i * (x₀ i).1, (x₀ i).2) (P i))
    (hvan : ∀ y ∈ cochains (Γ := Γ) g h c r 2, coboundary g h c r 2 y = 0 →
      (∀ i s, EndMeets g h c r i s → y s = 0) →
        ∃ e ∈ cochains g h c r 1, coboundary g h c r 1 e = y ∧
          ∀ i, cuspClass (g i) e (pathWord (P i)) = 0)
    (z : ι → ℂ) :
    ∃ x ∈ cochains g h c r 1,
      coboundary g h c r 1 x = 0 ∧ ∀ i, cuspClass (g i) x (pathWord (P i)) = z i := by
  set u : ι → Sl2 := fun i => Sl2.adjoint (toIsometryEquiv (g i)) !₂[0, 0, z i]
  have hu : ∀ i, ∃ w, Sl2.adjoint (m i).1 w - w = Sl2.adjoint (l i).1 (u i) - u i := fun i => by
    refine hD.exists_adjoint_sub_eq i ?_
    rw [map_sub, PiLp.sub_apply]
    have h2 := hD.frameAdjoint_lattice_two i 0 1 (u i)
    simp only [zpow_zero, zpow_one, one_mul] at h2
    rw [h2, sub_self]
  choose w hw using hu
  have hf : ∀ i, ∃ f : Γ × V → Sl2, ∀ p : Γ × V,
      f (m i * p.1, p.2) = Sl2.adjoint (m i).1 (f p) + u i ∧
      f (l i * p.1, p.2) = Sl2.adjoint (l i).1 (f p) + w i := fun i =>
    hD.exists_latticePrimitive i (fun _ => u i) (fun _ => w i) fun p => by
      have := hw i
      rw [← sub_eq_zero] at this ⊢
      rw [← this]
      abel
  choose f hf using hf
  obtain ⟨E, hE, hEe⟩ := hC.exists_extendEnd hD (n := 1) (fun i s => f i (s 1) - f i (s 0))
    (fun i s _ => by
      show f i (m i * (s 1).1, (s 1).2) - f i (m i * (s 0).1, (s 0).2) = _
      rw [(hf i (s 1)).1, (hf i (s 0)).1, map_sub]
      abel)
    (fun i s _ => by
      show f i (l i * (s 1).1, (s 1).2) - f i (l i * (s 0).1, (s 0).2) = _
      rw [(hf i (s 1)).2, (hf i (s 0)).2, map_sub]
      abel)
  have hpair : ∀ i p q, EndMeets g h c r i ![p, q] → E ![p, q] = f i q - f i p :=
    fun i p q hpq => by
      rw [hEe i _ hpq]
      rfl
  obtain ⟨e, he, hde, hze⟩ := hvan _ (coboundary_mem_cochains hE) (coboundary_coboundary E)
    fun i s hs => by
      have h2 : ∀ j k : Fin 3, EndMeets g h c r i ![s j, s k] := fun j k => by
        convert hs.comp ![j, k] using 1
        funext a
        fin_cases a <;> rfl
      rw [coboundary_one_apply _ hs.meets, hpair i _ _ (h2 1 2), hpair i _ _ (h2 0 2),
        hpair i _ _ (h2 0 1)]
      abel
  refine ⟨E - e, Submodule.sub_mem _ hE he, by rw [map_sub, hde, sub_self], fun i => ?_⟩
  have hsub : ∀ wd : FreeGroup (Edge V Γ),
      edgeSum (E - e) wd = edgeSum E wd - edgeSum e wd := fun wd => by
    induction wd using FreeGroup.induction_on with
    | C1 => simp [edgeSum_one]
    | of t => simp [edgeSum_of]
    | inv_of t ih => rw [edgeSum_inv, edgeSum_inv, edgeSum_inv, ih]; abel
    | mul v w hv hw => rw [edgeSum_mul, edgeSum_mul, edgeSum_mul, hv, hw]; abel
  have h1 := hze i
  rw [cuspClass] at h1 ⊢
  rw [hsub, map_sub, PiLp.sub_apply, h1, sub_zero,
    edgeSum_pathWord_eq_sub (hpair i) (hP i), (hf i (x₀ i)).1, ← Sl2.frameAdjoint, map_sub,
    map_add, PiLp.sub_apply, PiLp.add_apply]
  have h2 := hD.frameAdjoint_lattice_two i 1 0 (f i (x₀ i))
  simp only [zpow_zero, zpow_one, mul_one] at h2
  rw [h2, Sl2.frameAdjoint_adjoint]
  simp

/-- A closed two-cochain whose primitives in the ends have vanishing loop classes is exact, if
closed two-cochains are exact in each strip and those vanishing there are exact. -/
theorem exists_coboundary_eq_of_loop_of_endVanishing [Finite ι]
    {x₀ : ι → Γ × V} {P Q : ι → List (Γ × V)}
    (hP : ∀ i, IsEndPath g h c r i (x₀ i) (m i * (x₀ i).1, (x₀ i).2) (P i))
    (hQ : ∀ i, IsEndPath g h c r i (x₀ i) (l i * (x₀ i).1, (x₀ i).2) (Q i))
    (hvan : ∀ y ∈ cochains (Γ := Γ) g h c r 2, coboundary g h c r 2 y = 0 →
      (∀ i s, EndMeets g h c r i s → y s = 0) → ∃ e ∈ cochains g h c r 1,
        coboundary g h c r 1 e = y)
    {y : (Fin 3 → Γ × V) → Sl2} (hy : y ∈ cochains g h c r 2)
    (hd : coboundary g h c r 2 y = 0)
    (hstrip : ∀ i, ∃ e, ∀ s, EndMeets g h c r i s → coboundary g h c r 1 e s = y s)
    (hz : ∀ i e, (∀ s ∈ endTriples g h c r i, coboundary g h c r 1 e s = y s) →
      cuspClass (g i) e (loopWord (m i) (l i) (P i) (Q i)) = 0) :
    ∃ x ∈ cochains g h c r 1, coboundary g h c r 1 x = y := by
  have hprim : ∀ i, ∃ e' : (Fin 2 → Γ × V) → Sl2,
      (∀ s, EndMeets g h c r i s → coboundary g h c r 1 e' s = y s) ∧
      (∀ s, EndMeets g h c r i s → e' (translate (m i) s) = Sl2.adjoint (m i).1 (e' s)) ∧
      ∀ s, EndMeets g h c r i s → e' (translate (l i) s) = Sl2.adjoint (l i).1 (e' s) := fun i => by
    obtain ⟨e, he⟩ := hstrip i
    exact hC.exists_equivariant_endPrimitive hD (hP i) (hQ i) hy.2 he (hz i e he)
  choose e he hem hel using hprim
  obtain ⟨E, hE, hEe⟩ := hC.exists_extendEnd hD e hem hel
  obtain ⟨x, hx, hdx⟩ := hvan (y - coboundary g h c r 1 E)
    (Submodule.sub_mem _ hy (coboundary_mem_cochains hE))
    (by rw [map_sub, hd, coboundary_coboundary, sub_zero]) fun i s hs => by
      have h2 : ∀ j k : Fin 3, E ![s j, s k] = e i ![s j, s k] := fun j k => hEe i _ (by
        convert hs.comp ![j, k] using 1
        funext a
        fin_cases a <;> rfl)
      rw [Pi.sub_apply, ← he i s hs, coboundary_one_apply _ hs.meets,
        coboundary_one_apply _ hs.meets, h2, h2, h2, sub_self]
  exact ⟨x + E, Submodule.add_mem _ hx hE, by rw [map_add, hdx, sub_add_cancel]⟩

end IsCoreCover

end Canon

end
