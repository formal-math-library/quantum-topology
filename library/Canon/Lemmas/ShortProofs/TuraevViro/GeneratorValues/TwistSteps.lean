/-
The straight and the wound arc of the annulus as subdivided paths.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PathSystem
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistBand

/-!
# The paths of a twist

Four paths of equally many steps, the two circles, a straight arc and an arc wound once around,
have at the two marked points the orders of the configuration of a twist.  They cut the sphere
into the two discs and two cells with a side of each arc.  So the functionals of the bands of one
shape along the circles and either arc differ on fixed string nets by the twist.

## Main definitions

* `IsTwistSteps`: the four paths.

## Main results

* `IsTwistSteps.isTwistPaths`: their ends have the configuration of a twist.
* `IsTwistSteps.face_ne`: an arc has different cells on its two sides.
* `IsTwistSteps.bandNet_eq_mul`: the two functionals.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open TuraevViro.Excision (leftDualColours)

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {N : ℕ}
  {p : Fin 4 → Fin (N + 1) → D}

/-- The four paths: `0` is the first circle read back from its marked point, `1` the second one
read from its marked point, `2` the straight and `3` the wound arc, both read from the first
marked point.  The rotations at the marked points are those of the straight and the wound arc. -/
structure IsTwistSteps (M : CombinatorialMapB D V E F) (p : Fin 4 → Fin (N + 1) → D) : Prop
    extends IsPathSystem M p where
  rot_first : M.rot (p 0 0) = p 2 0 ∧ M.rot (p 2 0) = p 3 0 ∧
    M.rot (p 3 0) = M.flip (p 0 (Fin.last N)) ∧ M.rot (M.flip (p 0 (Fin.last N))) = p 0 0
  rot_second : M.rot (p 1 0) = M.flip (p 2 (Fin.last N)) ∧
    M.rot (M.flip (p 2 (Fin.last N))) = M.flip (p 3 (Fin.last N)) ∧
    M.rot (M.flip (p 3 (Fin.last N))) = M.flip (p 1 (Fin.last N)) ∧
    M.rot (M.flip (p 1 (Fin.last N))) = p 1 0

namespace IsTwistSteps

variable (h : IsTwistSteps M p)

include h

/-- The ends of the paths, listed. -/
theorem isEnd_iff_mem (x : D) :
    h.toIsPathSystem.IsEnd x ↔ x ∈ [p 0 0, p 2 0, p 3 0, M.flip (p 0 (Fin.last N)), p 1 0,
      M.flip (p 2 (Fin.last N)), M.flip (p 3 (Fin.last N)), M.flip (p 1 (Fin.last N))] := by
  simp only [IsPathSystem.IsEnd, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, List.mem_cons,
    List.not_mem_nil, Fin.succ_zero_eq_one, Fin.reduceSucc]
  tauto

/-- **The ends of the paths have the configuration of a twist.** -/
theorem isTwistPaths :
    IsTwistPaths M (p 0 0) (p 2 0) (p 3 0) (M.flip (p 0 (Fin.last N))) (p 1 0)
      (M.flip (p 2 (Fin.last N))) (M.flip (p 3 (Fin.last N))) (M.flip (p 1 (Fin.last N))) := by
  have hend := fun i => h.isPathEnd i fun x hx => (h.isEnd_iff_mem x).2 hx
  refine ⟨h.rot_first, h.rot_second, ?_, ⟨hend 0, hend 1⟩, hend 2, hend 3⟩
  have hmap : [((0 : Fin 4), (0 : Fin (N + 1)), true), (2, 0, true), (3, 0, true),
      (0, Fin.last N, false), (1, 0, true), (2, Fin.last N, false), (3, Fin.last N, false),
      (1, Fin.last N, false)].Nodup := by
    simp
  exact hmap.map h.bijective.1

/-- The cells: beside each path the number of the cell, on the left and on the right. -/
theorem exists_cellNumber : ∃ c : D → Fin 4, (∀ x y, M.face x = M.face y → c x = c y) ∧
    ∀ i a, c (p i a) = ![0, 1, 1, 0] i ∧ c (M.flip (p i a)) = ![2, 3, 0, 1] i := by
  let e := Equiv.ofBijective _ h.bijective
  let c : D → Fin 4 := fun x =>
    cond (e.symm x).2.2 (![0, 1, 1, 0] (e.symm x).1) (![2, 3, 0, 1] (e.symm x).1)
  have hc : ∀ i a, c (p i a) = ![0, 1, 1, 0] i ∧ c (M.flip (p i a)) = ![2, 3, 0, 1] i :=
    fun i a => by
      have e₁ : e.symm (p i a) = (i, a, true) := e.symm_apply_eq.2 rfl
      have e₂ : e.symm (M.flip (p i a)) = (i, a, false) := e.symm_apply_eq.2 rfl
      simp [c, e₁, e₂]
  have hs : ∀ {x y}, M.rot y = M.flip x → (M.rot⁻¹ * M.flip) x = y := fun e => by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, e]
  obtain ⟨f₁, f₂, f₃, f₄⟩ := h.rot_first
  obtain ⟨s₁, s₂, s₃, s₄⟩ := h.rot_second
  have hstep : ∀ x, c ((M.rot⁻¹ * M.flip) x) = c x := by
    intro x
    obtain ⟨i, a, rfl | rfl⟩ := h.eq_or_flip x
    · rcases Fin.eq_castSucc_or_eq_last a with ⟨b, rfl⟩ | rfl
      · rw [hs (h.inner i b).2, (hc _ _).1, (hc _ _).1]
      · rw [(hc _ _).1]
        match i with
        | 0 => rw [hs f₃, (hc _ _).1]; rfl
        | 1 => rw [hs s₃, (hc _ _).2]; rfl
        | 2 => rw [hs s₁, (hc _ _).1]; rfl
        | 3 => rw [hs s₂, (hc _ _).2]; rfl
    · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
      · rw [(hc _ _).2]
        match i with
        | 0 => rw [hs (y := M.flip (p 0 (Fin.last N))) (by rw [M.flip_flip]; exact f₄),
            (hc _ _).2]
        | 1 => rw [hs (y := M.flip (p 1 (Fin.last N))) (by rw [M.flip_flip]; exact s₄),
            (hc _ _).2]
        | 2 => rw [hs (y := p 0 0) (by rw [M.flip_flip]; exact f₁), (hc _ _).1]; rfl
        | 3 => rw [hs (y := p 2 0) (by rw [M.flip_flip]; exact f₂), (hc _ _).1]; rfl
      · rw [hs (by rw [M.flip_flip]; exact (h.inner i b).1), (hc _ _).2, (hc _ _).2]
  refine ⟨c, fun x y e => ?_, hc⟩
  obtain ⟨n, hn⟩ := ((M.face_eq_iff x y).1 e).exists_nat_pow_eq
  subst hn
  clear e
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply (M.rot⁻¹ * M.flip), hstep, ← ih]

/-- **An arc has different cells on its two sides.** -/
theorem face_ne (a b : Fin (N + 1)) :
    M.face (M.flip (p 3 a)) ≠ M.face (p 3 b) ∧ M.face (p 2 a) ≠ M.face (M.flip (p 2 b)) := by
  obtain ⟨c, hc, hv⟩ := h.exists_cellNumber
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := hc _ _ e
    rw [(hv _ _).1, (hv _ _).2] at this
    exact absurd this (by decide : ![(2 : Fin 4), 3, 0, 1] 3 ≠ ![0, 1, 1, 0] 3)
  · have := hc _ _ e
    rw [(hv _ _).1, (hv _ _).2] at this
    exact absurd this (by decide : ![(0 : Fin 4), 1, 1, 0] 2 ≠ ![2, 3, 0, 1] 2)

/-- The darts off one arc are those at none of its inner points and none of its ends. -/
theorem forall_ne_iff (i : Fin 4) (x : D) :
    (∀ a, x ≠ p i a ∧ x ≠ M.flip (p i a)) ↔
      (∀ u ∈ innerDarts M p i, x ≠ u ∧ x ≠ M.rot u) ∧
        x ≠ p i 0 ∧ x ≠ M.flip (p i (Fin.last N)) := by
  simp only [innerDarts, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, (h.inner _ _).1]
  refine ⟨fun hx => ⟨fun a => ⟨(hx _).2, (hx _).1⟩, (hx 0).1, (hx _).2⟩,
    fun ⟨hin, h₀, hN⟩ a => ⟨?_, ?_⟩⟩
  · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
    exacts [h₀, (hin b).2]
  · rcases Fin.eq_castSucc_or_eq_last a with ⟨b, rfl⟩ | rfl
    exacts [(hin b).1, hN]

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {o : Orientation M} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {Y : F → Option (Center C)} {Rm : Type t} [Finite Rm] {ρ : Type*} [Fintype ρ]
  {S : BandShape C Rm ρ} {Γ₀ Γ₁ : Set E} {j : Rm → D} {disc : ρ → F} {g : D → D}

/-- **The two functionals differ by the twist.**  `g` carries the spine of the circles and the
straight arc, step by step, to that of the circles and the wound arc. -/
theorem bandNet_eq_mul
    (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
    (hθ : IsRibbon (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality))
    (r : {r : TensorCat.SimpleClass C → k //
      ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (hr : ∀ i, r.1 (TensorCat.SimpleClass.dual k i) = r.1 i)
    (hbase : ∀ f, h.toIsPathSystem.IsEnd (base.1 f))
    (hΓ₀ : ∀ x, M.edge x ∈ Γ₀ ↔ ∀ a, x ≠ p 3 a ∧ x ≠ M.flip (p 3 a))
    (hΓ₁ : ∀ x, M.edge x ∈ Γ₁ ↔ ∀ a, x ≠ p 2 a ∧ x ≠ M.flip (p 2 a))
    (hg : IsSpineMap M {f | Y f = none} Γ₀ M {f | Y f = none} Γ₁ g)
    (hgp : ∀ a, g (p 0 a) = p 0 a ∧ g (p 1 a) = p 1 a ∧ g (p 2 a) = p 3 a)
    (h₀ : IsBandIn S M o base Y Γ₀ j disc) (hs₀ : h₀.cutRim.IsCutSphere k C o base)
    (h₁ : IsBandIn S M o base Y Γ₁ (g ∘ j) disc) (hs₁ : h₁.cutRim.IsCutSphere k C o base)
    {b₀ : Rm} (hb₀ : M.vert (g (j b₀)) ≠ M.vert (M.flip (g (j b₀))))
    {t : k} (ht : (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app
        (treeColour (leftDualColours Y (M.face (M.flip (p 1 (Fin.last N))))) ⊗
          𝟙_ (DrinfeldCenter C)) = t • 𝟙 _)
    (gr : ∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) (θ : ∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k)
    (w : k) {z : extendedSpace k C M o base.1 (leftDualColours Y)}
    (hz : z ∈ fixedNets k M o base.1 (leftDualColours Y)) :
    h₁.bandNet hs₁ gr θ r w z = t * h₀.bandNet hs₀ gr θ r w z := by
  have hP := h.toIsPathSystem
  obtain ⟨p', hp', hor⟩ := hP.exists_orientation
  have hmem : ∀ v, v ∈ innerDarts M p 3 ++ innerDarts M p 2 ++
      (innerDarts M p 0 ++ innerDarts M p 1) ↔ ∃ i, v ∈ innerDarts M p i := fun v => by
    simp only [List.mem_append, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
      Fin.succ_zero_eq_one, Fin.reduceSucc]
    tauto
  have hin : ∀ i a, M.flip (p i (Fin.castSucc a)) ∈ innerDarts M p i := fun i a =>
    List.mem_map_of_mem (List.mem_finRange a)
  have hgflip : ∀ i, i = 0 ∨ i = 1 ∨ i = 2 → ∀ a,
      g (M.flip (p i a)) = M.flip (g (p i a)) := fun i hi a => hg.flip_eq _ ((hΓ₀ _).2 fun b =>
    ⟨fun e => by obtain ⟨rfl, -⟩ := hP.eq_of_eq e; simp at hi, hP.ne_flip⟩)
  have hpath : ∀ i (a : List D) (v : D) (b : List D), innerDarts M p i = a ++ v :: b →
      (∀ (is : List (Fin 4)), ∀ u ∈ is.flatMap (innerDarts M p),
        M.flip v ≠ u ∧ M.flip v ≠ M.rot u) ∨ ∃ u ∈ a, M.flip v = M.rot u := fun i a v b e =>
    (hP.innerDarts_reached e).imp_left fun he is u hu => by
      obtain ⟨j, -, hu⟩ := List.mem_flatMap.1 hu
      exact (hP.isEnd_iff _).1 he j u hu
  have hsep : ∀ i v, v ∈ innerDarts M p i → ∀ x ∈ [v, M.flip v, M.flip (M.rot v)],
      ∀ j, i ≠ j → ∀ u ∈ innerDarts M p j, x ≠ u ∧ x ≠ M.rot u := fun i v hv x hx j hij =>
    hP.ne_innerDarts hij hv x hx
  refine IsBandIn.bandNet_eq_mul_of_twistPaths (p := p') (lq := innerDarts M p 3)
    (ll := innerDarts M p 2) (lc := innerDarts M p 0 ++ innerDarts M p 1) hdim hθ r hr
    h.isTwistPaths (fun v hv => ?_) ?_ ?_ (fun x => ?_) ?_ ?_ ?_ ?_ (h.face_ne _ _).1
    (h.face_ne _ _).2 (fun f => (h.isEnd_iff_mem _).1 (hbase f))
    (fun x => (hΓ₀ x).trans (h.forall_ne_iff 3 x)) (fun x => (hΓ₁ x).trans (h.forall_ne_iff 2 x))
    hg (hgp 0).2.2 ?_ ?_ (fun x hx => ?_) h₀ hs₀ h₁ hs₁ hb₀ ht gr θ w hz
  · obtain ⟨i, hi⟩ := (hmem v).1 hv
    exact ⟨(hP.rot_innerDarts hi).1, (hP.rot_innerDarts hi).2, hor i v hi⟩
  · simpa [List.append_assoc] using hP.nodup_vertices (is := [3, 2, 0, 1]) (by decide)
  · intro L hL a v b e
    have hsingle : ∀ i, innerDarts M p i = a ++ v :: b →
        (∀ (is : List (Fin 4)), ∀ u ∈ is.flatMap (innerDarts M p),
          M.flip v ≠ u ∧ M.flip v ≠ M.rot u) ∨ ∃ u ∈ a, M.flip v = M.rot u := fun i => hpath i a v b
    rcases hL with rfl | rfl | rfl
    · exact (hsingle 3 e).imp_left fun h' u hu => h' [3] u (by simpa using hu)
    · exact (hsingle 2 e).imp_left fun h' u hu => h' [2] u (by simpa using hu)
    · rcases List.append_eq_append_iff.1 e with ⟨c, rfl, e'⟩ | ⟨c, e', hc⟩
      · exact (hpath 1 c v b e').imp (fun h' u hu => h' [0, 1] u (by simpa using hu))
          fun ⟨u, hu, hu'⟩ => ⟨u, List.mem_append_right _ hu, hu'⟩
      · rcases c with - | ⟨c₀, c⟩
        · refine (hpath 1 [] v b ?_).imp (fun h' u hu => h' [0, 1] u (by simpa using hu))
            fun ⟨u, hu, _⟩ => absurd hu List.not_mem_nil
          simpa using hc.symm
        · rw [List.cons_append, List.cons.injEq] at hc
          obtain ⟨rfl, -⟩ := hc
          exact (hpath 0 a v c e').imp_left fun h' u hu => h' [0, 1] u (by simpa using hu)
  · rw [← h.isEnd_iff_mem, hP.isEnd_iff]
    exact ⟨fun H v hv => ((hmem v).1 hv).elim fun i hi => H i v hi,
      fun H i v hv => H v ((hmem v).2 ⟨i, hv⟩)⟩
  · exact fun v hv x hx u hu => hsep 2 v hv x hx 3 (by decide) u hu
  · intro v hv x hx u hu
    simp only [List.mem_append] at hv hu
    rcases hv with hv | hv <;> rcases hu with hu | hu <;>
      exact hsep _ v hv x hx _ (by decide) u hu
  · exact ⟨N, hP.iterate_flip_rot 3 (Fin.last N), fun m hm => ⟨_, hin 3 ⟨m, hm⟩,
      Or.inl (hP.iterate_flip_rot 3 (Fin.castSucc ⟨m, hm⟩))⟩⟩
  · exact ⟨N, hP.iterate_flip_rot 2 (Fin.last N), fun m hm => ⟨_, hin 2 ⟨m, hm⟩,
      Or.inl (hP.iterate_flip_rot 2 (Fin.castSucc ⟨m, hm⟩))⟩⟩
  · simp only [innerDarts, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply, hgflip 2 (by simp), (hgp _).2.2]
  · simp only [innerDarts, List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun a _ => ?_)
      (List.map_congr_left fun a _ => ?_)
    · simp only [Function.comp_apply, hgflip 0 (by simp), (hgp _).1]
    · simp only [Function.comp_apply, hgflip 1 (by simp), (hgp _).2.1]
  · obtain ⟨i, a, rfl | rfl⟩ := hP.eq_or_flip x
    · fin_cases i
      · exact congrArg p'.1 (hgp a).1
      · exact congrArg p'.1 (hgp a).2.1
      · exact (congrArg p'.1 (hgp a).2.2).trans ((hp' 3 a).trans (hp' 2 a).symm)
      · exact absurd rfl ((hΓ₀ _).1 hx a).1
    · fin_cases i
      · exact congrArg p'.1 ((hgflip 0 (by simp) a).trans (congrArg M.flip (hgp a).1))
      · exact congrArg p'.1 ((hgflip 1 (by simp) a).trans (congrArg M.flip (hgp a).2.1))
      · refine (congrArg p'.1
          ((hgflip 2 (by simp) a).trans (congrArg M.flip (hgp a).2.2))).trans ?_
        rw [p'.2, p'.2, hp', hp']
      · exact absurd rfl ((hΓ₀ _).1 hx a).2

end IsTwistSteps

end ShortProofs.TuraevViroExtended
