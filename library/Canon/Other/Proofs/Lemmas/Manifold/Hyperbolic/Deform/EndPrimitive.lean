import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.EndExtension

/-!
# Sums over paths in an end and equivariant primitives there

Over a path in an end the sum of a difference telescopes. A primitive in an end of an equivariant
two-cochain can be made equivariant for the lattice exactly when the lower-left coordinate of its
sum over the commutator loop vanishes.

## Main results

* `Canon.CoreCover.edgeSum_translateWord_pathWord`
* `Canon.IsCoreCover.exists_lattice_increment`
* `Canon.IsCoreCover.exists_equivariant_endPrimitive`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3 CoreCover

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ} {m l : ι → Γ} {τ : ι → ℂ}

namespace CoreCover

/-- A pair meets in a strip when some point of it is in both cells. -/
theorem endMeets_pair_iff {i : ι} {p q : Γ × V} :
    EndMeets g h c r i ![p, q] ↔
      (cell g h c r p ∩ cell g h c r q ∩ endStrip g h r i).Nonempty := by
  constructor <;> rintro ⟨z, hz, hzs⟩
  · rw [mem_iInter] at hz
    exact ⟨z, ⟨hz 0, hz 1⟩, hzs⟩
  · exact ⟨z, mem_iInter.2 fun j => by fin_cases j; exacts [hz.1, hz.2], hzs⟩

/-- The first index of a path in an end to another index has a cell that meets the strip. -/
theorem IsEndPath.endMeets_head {i : ι} {x y : Γ × V} {P : List (Γ × V)}
    (hP : IsEndPath g h c r i x y P) (hxy : x ≠ y) : EndMeets g h c r i ![x] := by
  obtain ⟨hc, hx, hy⟩ := hP
  match P, hc, hx, hy with
  | [], _, hx, _ => simp at hx
  | [p], _, hx, hy => exact absurd ((Option.some.inj hx).symm.trans (Option.some.inj hy)) hxy
  | p :: q :: P, hc, hx, _ =>
    obtain rfl : p = x := by simpa using hx
    obtain ⟨z, ⟨hzp, -⟩, hzs⟩ := (List.isChain_cons_cons.1 hc).1
    exact ⟨z, mem_iInter.2 fun j => by fin_cases j; exact hzp, hzs⟩

/-- The sum over a translated path of a cochain that is equivariant up to a difference. -/
theorem edgeSum_translateWord_pathWord {i : ι} {e : (Fin 2 → Γ × V) → Sl2} {γ : Γ}
    {f : Γ × V → Sl2}
    (hf : ∀ p q, EndMeets g h c r i ![p, q] →
      e (translate γ ![p, q]) = Sl2.adjoint γ.1 (e ![p, q]) + (f q - f p))
    {x y : Γ × V} {P : List (Γ × V)} (hP : IsEndPath g h c r i x y P) :
    edgeSum e (translateWord γ (pathWord P)) =
      Sl2.adjoint γ.1 (edgeSum e (pathWord P)) + (f y - f x) := by
  induction P generalizing x with
  | nil => simp [IsEndPath] at hP
  | cons p P ih =>
    obtain ⟨hc, hx, hy⟩ := hP
    obtain rfl : p = x := by simpa using hx
    cases P with
    | nil =>
      obtain rfl : p = y := by simpa using hy
      simp [pathWord_singleton, edgeSum_one]
    | cons q P =>
      rw [List.isChain_cons_cons] at hc
      have h1 := hf p q (endMeets_pair_iff.2 hc.1)
      rw [show translate γ ![p, q] = ![(γ * p.1, p.2), (γ * q.1, q.2)] by
        funext j; fin_cases j <;> rfl] at h1
      rw [pathWord_cons_cons, map_mul, edgeSum_mul, ih ⟨hc.2, rfl, by simpa using hy⟩, translateWord,
        FreeGroup.map.of, edgeSum_of, h1, edgeSum_mul, edgeSum_of, map_add]
      abel

/-- The sum over a path of a difference. -/
theorem edgeSum_pathWord_eq_sub {i : ι} {e : (Fin 2 → Γ × V) → Sl2} {f : Γ × V → Sl2}
    (hf : ∀ p q, EndMeets g h c r i ![p, q] → e ![p, q] = f q - f p)
    {x y : Γ × V} {P : List (Γ × V)} (hP : IsEndPath g h c r i x y P) :
    edgeSum e (pathWord P) = f y - f x := by
  induction P generalizing x with
  | nil => simp [IsEndPath] at hP
  | cons p P ih =>
    obtain ⟨hc, hx, hy⟩ := hP
    obtain rfl : p = x := by simpa using hx
    cases P with
    | nil =>
      obtain rfl : p = y := by simpa using hy
      simp [pathWord_singleton, edgeSum_one]
    | cons q P =>
      rw [List.isChain_cons_cons] at hc
      rw [pathWord_cons_cons, edgeSum_mul, ih ⟨hc.2, rfl, by simpa using hy⟩, edgeSum_of,
        hf p q (endMeets_pair_iff.2 hc.1)]
      abel

/-- The coboundary in degree one at a triple. -/
theorem coboundary_one_apply (x : (Fin 2 → Γ × V) → Sl2) {s : Fin 3 → Γ × V}
    (hs : Meets g h c r s) :
    coboundary g h c r 1 x s = x ![s 1, s 2] - x ![s 0, s 2] + x ![s 0, s 1] := by
  rw [← edgeSum_triangleWord x hs]
  simp [triangleWord, edgeSum_mul, edgeSum_inv, edgeSum_of]
  abel

end CoreCover

namespace IsCoreCover

variable (hC : IsCoreCover Γ g h c r)
include hC

/-- An equivariant two-cochain with a primitive in an end: translating the primitive adds a
difference. -/
theorem exists_lattice_increment [Finite ι] (hD : IsCuspData Γ g h m l τ) (i : ι) (γ : Γ)
    (hγ : ∀ n (s : Fin (n + 1) → Γ × V),
      EndMeets g h c r i (translate γ s) ↔ EndMeets g h c r i s)
    {y : (Fin 3 → Γ × V) → Sl2} (hy : ∀ s, y (translate γ s) = Sl2.adjoint γ.1 (y s))
    {e : (Fin 2 → Γ × V) → Sl2}
    (he : ∀ s, EndMeets g h c r i s → coboundary g h c r 1 e s = y s) :
    ∃ φ : Γ × V → Sl2, (∀ p, ¬ EndMeets g h c r i ![p] → φ p = 0) ∧
      ∀ p q, EndMeets g h c r i ![p, q] →
        e (translate γ ![p, q]) = Sl2.adjoint γ.1 (e ![p, q]) + (φ q - φ p) := by
  classical
  have := isOpenEmbedding_toEuclidean.locallyPathConnectedSpace
  have := CoreCover.simplyConnectedSpace_endStrip (g := g) (i := i) (hD.height_pos i) hC.radius_pos
  set U : Γ × V → Set UpperHalfSpace3 := fun x => cell g h c r x ∩ endStrip g h r i
  have hSo : IsOpen (endStrip g h r i) :=
    (isOpen_lt continuous_const (continuous_height.comp (continuous_const_smul _))).inter
      (isOpen_lt (continuous_height.comp (continuous_const_smul _)) continuous_const)
  have hcov : endStrip g h r i ⊆ ⋃ x, U x := fun p hp => by
    obtain ⟨x, hx⟩ := mem_iUnion.1
      (hC.coreRegion_subset_iUnion_cell (hC.endStrip_subset_coreRegion i hp))
    exact mem_iUnion.2 ⟨x, hx, hp⟩
  set D : Γ × V → Γ × V → Sl2 :=
    fun p q => e (translate γ ![p, q]) - Sl2.adjoint γ.1 (e ![p, q])
  obtain ⟨b, hb⟩ := exists_primitive hSo (fun x => (isOpen_cell hD x).inter hSo)
    (fun x => hC.isPreconnected_cell_endStrip x i) (fun x => inter_subset_right) hcov
    (fun p q => Multiplicative.ofAdd (D p q))
    (fun p q k ⟨z, ⟨⟨hp, hzs⟩, hq, _⟩, hk, _⟩ => by
      have hs : EndMeets g h c r i ![p, q, k] :=
        ⟨z, mem_iInter.2 fun j => by fin_cases j <;> assumption, hzs⟩
      have h1 := he _ ((hγ 2 _).2 hs)
      rw [hy, ← he _ hs, coboundary_one_apply _ ((hγ 2 _).2 hs).meets,
        coboundary_one_apply _ hs.meets] at h1
      rw [← ofAdd_add]
      refine congrArg _ (sub_eq_zero.1 ?_)
      have ht : ∀ u v : Γ × V, translate γ ![u, v] = ![(γ * u.1, u.2), (γ * v.1, v.2)] := fun u v =>
        funext fun j => by fin_cases j <;> rfl
      simp only [translate, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_add, map_sub] at h1
      simp only [D, ht]
      rw [← sub_eq_zero] at h1
      rw [← h1]
      abel)
  refine ⟨fun p => if EndMeets g h c r i ![p] then -(b p).toAdd else 0, fun p hp => if_neg hp,
    fun p q hpq => ?_⟩
  obtain ⟨z, ⟨hzp, hzq⟩, hzs⟩ := endMeets_pair_iff.1 hpq
  have hone : ∀ u : Γ × V, z ∈ cell g h c r u → EndMeets g h c r i ![u] := fun u hu =>
    ⟨z, mem_iInter.2 fun j => by fin_cases j; exact hu, hzs⟩
  simp only [if_pos (hone p hzp), if_pos (hone q hzq)]
  have h2 := congrArg Multiplicative.toAdd (hb p q ⟨z, ⟨hzp, hzs⟩, hzq, hzs⟩)
  simp only [toAdd_ofAdd, toAdd_mul, toAdd_inv, D] at h2
  rw [sub_eq_iff_eq_add] at h2
  rw [h2]
  abel

/-- A primitive of an equivariant two-cochain in an end can be made equivariant for the lattice
if its sum over the commutator loop has lower-left coordinate zero. -/
theorem exists_equivariant_endPrimitive [Finite ι] (hD : IsCuspData Γ g h m l τ) {i : ι}
    {x : Γ × V} {P Q : List (Γ × V)} (hP : IsEndPath g h c r i x (m i * x.1, x.2) P)
    (hQ : IsEndPath g h c r i x (l i * x.1, x.2) Q) {y : (Fin 3 → Γ × V) → Sl2}
    (hy : ∀ (γ : Γ) s, y (translate γ s) = Sl2.adjoint γ.1 (y s)) {e : (Fin 2 → Γ × V) → Sl2}
    (he : ∀ s, EndMeets g h c r i s → coboundary g h c r 1 e s = y s)
    (hz : cuspClass (g i) e (loopWord (m i) (l i) P Q) = 0) :
    ∃ e' : (Fin 2 → Γ × V) → Sl2,
      (∀ s, EndMeets g h c r i s → coboundary g h c r 1 e' s = y s) ∧
      (∀ s, EndMeets g h c r i s → e' (translate (m i) s) = Sl2.adjoint (m i).1 (e' s)) ∧
      ∀ s, EndMeets g h c r i s → e' (translate (l i) s) = Sl2.adjoint (l i).1 (e' s) := by
  have hγm : ∀ n (s : Fin (n + 1) → Γ × V), EndMeets g h c r i (translate (m i) s) ↔
      EndMeets g h c r i s := fun n s => by simpa using hD.endMeets_translate_iff i 1 0 s
  have hγl : ∀ n (s : Fin (n + 1) → Γ × V), EndMeets g h c r i (translate (l i) s) ↔
      EndMeets g h c r i s := fun n s => by simpa using hD.endMeets_translate_iff i 0 1 s
  obtain ⟨φ, hφ0, hφ⟩ := hC.exists_lattice_increment hD i (m i) hγm (hy _) he
  obtain ⟨ψ, hψ0, hψ⟩ := hC.exists_lattice_increment hD i (l i) hγl (hy _) he
  have htr : ∀ (γ : Γ) (p : Γ × V), (![(γ * p.1, p.2)] : Fin 1 → Γ × V) = translate γ ![p] :=
    fun γ p => funext fun j => by fin_cases j; rfl
  set C : Γ × V → Sl2 := fun p =>
    φ (l i * p.1, p.2) + Sl2.adjoint (m i).1 (ψ p) -
      ψ (m i * p.1, p.2) - Sl2.adjoint (l i).1 (φ p)
  have hstep : ∀ p q, EndMeets g h c r i ![p, q] → C p = C q := fun p q hpq => by
    have ht : ∀ (γ : Γ) (u v : Γ × V),
        translate γ ![u, v] = ![(γ * u.1, u.2), (γ * v.1, v.2)] := fun γ u v =>
      funext fun j => by fin_cases j <;> rfl
    have hl' : EndMeets g h c r i ![(l i * p.1, p.2), (l i * q.1, q.2)] :=
      ht (l i) p q ▸ (hγl 1 _).2 hpq
    have hm' : EndMeets g h c r i ![(m i * p.1, p.2), (m i * q.1, q.2)] :=
      ht (m i) p q ▸ (hγm 1 _).2 hpq
    have h1 := hφ _ _ hl'
    have h2 := hψ _ _ hm'
    rw [← ht, hψ p q hpq, map_add, map_sub] at h1
    rw [← ht, hφ p q hpq, map_add, map_sub] at h2
    rw [translate_translate, ← hD.meridian_mul_longitude i, ← translate_translate] at h2
    rw [h1, ← Sl2.adjoint_mul, ← Sl2.adjoint_mul, ← Subgroup.coe_mul, ← Subgroup.coe_mul,
      hD.meridian_mul_longitude i, add_assoc, add_assoc, add_right_inj] at h2
    rw [← sub_eq_zero] at h2 ⊢
    rw [← neg_eq_zero, ← h2]
    simp only [C]
    abel
  -- the defect of commutation is constant on the end
  have hx : EndMeets g h c r i ![x] := hP.endMeets_head fun hxx => by
    have h1 : m i ^ (1 : ℤ) * l i ^ (0 : ℤ) = m i ^ (0 : ℤ) * l i ^ (0 : ℤ) := by
      have := mul_right_cancel (a := m i) (b := x.1) (c := 1)
        (by rw [one_mul]; exact (congrArg Prod.fst hxx).symm)
      simpa using this
    exact one_ne_zero (hD.lattice_injective i h1).1
  have hC' : ∀ p, EndMeets g h c r i ![p] → C p = C x := fun p hp => by
    have hSo : IsOpen (endStrip g h r i) :=
      (isOpen_lt continuous_const (continuous_height.comp (continuous_const_smul _))).inter
        (isOpen_lt (continuous_height.comp (continuous_const_smul _)) continuous_const)
    have := CoreCover.simplyConnectedSpace_endStrip (g := g) (i := i) (hD.height_pos i)
      hC.radius_pos
    obtain ⟨z, hz', hzs⟩ := hp
    obtain ⟨w, hw', hws⟩ := hx
    exact eq_of_forall_meet (isPreconnected_iff_preconnectedSpace.2 inferInstance)
      (fun q => (isOpen_cell hD q).inter hSo) (fun q hq => by
        obtain ⟨k, hk⟩ := mem_iUnion.1
          (hC.coreRegion_subset_iUnion_cell (hC.endStrip_subset_coreRegion i hq))
        exact mem_iUnion.2 ⟨k, hk, hq⟩) C
      (fun p q ⟨u, ⟨hup, hus⟩, huq, _⟩ => hstep p q (endMeets_pair_iff.2 ⟨u, ⟨hup, huq⟩, hus⟩))
      (i := p) (j := x) ⟨z, ⟨mem_iInter.1 hz' 0, hzs⟩, hzs⟩ ⟨w, ⟨mem_iInter.1 hw' 0, hws⟩, hws⟩
  have hC2 : Sl2.frameAdjoint (g i) (C x) 2 = 0 := by
    have hm2 : ∀ X, Sl2.frameAdjoint (g i) (Sl2.adjoint (m i).1 X) 2 =
        Sl2.frameAdjoint (g i) X 2 := fun X => by
      simpa using hD.frameAdjoint_lattice_two i 1 0 X
    have hl2 : ∀ X, Sl2.frameAdjoint (g i) (Sl2.adjoint (l i).1 X) 2 =
        Sl2.frameAdjoint (g i) X 2 := fun X => by
      simpa using hD.frameAdjoint_lattice_two i 0 1 X
    rw [cuspClass, ← Sl2.frameAdjoint, loopWord, edgeSum_mul, edgeSum_mul, edgeSum_mul,
      edgeSum_inv, edgeSum_inv, edgeSum_translateWord_pathWord hφ hQ,
      edgeSum_translateWord_pathWord hψ hP] at hz
    simp only [map_add, map_sub, map_neg, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, hm2,
      hl2] at hz
    simp only [C, map_add, map_sub, PiLp.add_apply, PiLp.sub_apply, hm2, hl2]
    linear_combination hz
  obtain ⟨v, hv⟩ := hD.exists_adjoint_sub_eq i hC2
  classical
  set ψ' : Γ × V → Sl2 := fun p => if EndMeets g h c r i ![p] then ψ p - v else 0
  obtain ⟨f, hf⟩ := hD.exists_latticePrimitive i φ ψ' fun p => by
    by_cases hp : EndMeets g h c r i ![p]
    · have hm' : EndMeets g h c r i ![(m i * p.1, p.2)] := htr (m i) p ▸ (hγm 0 _).2 hp
      simp only [ψ', if_pos hp, if_pos hm', map_sub]
      rw [← sub_eq_zero]
      have h1 := hC' p hp
      rw [← hv] at h1
      rw [← sub_eq_zero] at h1
      rw [← h1]
      simp only [C]
      abel
    · have hm' : ¬ EndMeets g h c r i ![(m i * p.1, p.2)] := fun h' =>
        hp ((hγm 0 _).1 (by rwa [← htr]))
      have hl' : ¬ EndMeets g h c r i ![(l i * p.1, p.2)] := fun h' =>
        hp ((hγl 0 _).1 (by rwa [← htr]))
      simp [ψ', if_neg hp, if_neg hm', hφ0 _ hp, hφ0 _ hl']
  refine ⟨fun s => e s - (f (s 1) - f (s 0)), fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · rw [← he s hs, coboundary_one_apply _ hs.meets, coboundary_one_apply _ hs.meets]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    abel
  · have h2 : s = ![s 0, s 1] := funext fun j => by fin_cases j <;> rfl
    show e (translate (m i) s) - (f (m i * (s 1).1, (s 1).2) - f (m i * (s 0).1, (s 0).2)) = _
    rw [(hf (s 1)).1, (hf (s 0)).1]
    conv_lhs => rw [h2, hφ (s 0) (s 1) (h2 ▸ hs), ← h2]
    simp only [map_sub]
    abel
  · have h2 : s = ![s 0, s 1] := funext fun j => by fin_cases j <;> rfl
    have h0 : ∀ j, EndMeets g h c r i ![s j] := fun j => by
      have := hs.comp (k := 0) ![j]
      rwa [show s ∘ ![j] = ![s j] from funext fun k => by fin_cases k; rfl] at this
    show e (translate (l i) s) - (f (l i * (s 1).1, (s 1).2) - f (l i * (s 0).1, (s 0).2)) = _
    rw [(hf (s 1)).2, (hf (s 0)).2]
    conv_lhs => rw [h2, hψ (s 0) (s 1) (h2 ▸ hs), ← h2]
    simp only [ψ', if_pos (h0 0), if_pos (h0 1), map_sub]
    abel

end IsCoreCover

end Canon

end
