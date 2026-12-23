import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Coherent
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Outside

/-!
# Signs of the lifted triangles

An orientation of the tetrahedra of a covered polyhedron gives each ordered triangle a sign in
each lifted tetrahedron on it. A lifted triangle with no vertex over the outside lies in two of
them, with opposite signs, and the faces of an ordered tetrahedron alternate.

## Main definitions

* `Canon.SphereTheorem.triangleSign`: the sign of an ordered triangle in a tetrahedron.
-/

open Set Topology Geometry
open scoped Manifold Classical

noncomputable section

namespace Canon.SphereTheorem

open TriangleSurface (IsTetrahedralOrientation)

variable {M X E : Type*} [TopologicalSpace M] [TopologicalSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]
  {p : X → M} {K K₂ : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}

/-- On the orders of one set of three, two alternating functions have a product that does not
depend on the order. -/
theorem smul_eq_smul_of_image_eq {α A : Type*} [AddCommGroup A] {F : (Fin 3 → α) → ℤ}
    {G : (Fin 3 → α) → A} {u : Finset α}
    (hF : ∀ τ, Function.Injective τ → Finset.univ.image τ = u → ∀ i j, i ≠ j →
      F (τ ∘ Equiv.swap i j) = -F τ)
    (hG : ∀ τ, Function.Injective τ → Finset.univ.image τ = u → ∀ i j, i ≠ j →
      G (τ ∘ Equiv.swap i j) = -G τ)
    {τ τ' : Fin 3 → α} (hτ : Function.Injective τ) (hτu : Finset.univ.image τ = u)
    (hτ' : Function.Injective τ') (hτ'u : Finset.univ.image τ' = u) :
    F τ' • G τ' = F τ • G τ := by
  have key : ∀ σ : Equiv.Perm (Fin 3), ∀ τ : Fin 3 → α, Function.Injective τ →
      Finset.univ.image τ = u → F (τ ∘ σ) • G (τ ∘ σ) = F τ • G τ := by
    intro σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one => intro τ _ _; rfl
    | swap_mul σ i j hij ih =>
      intro τ hτ hτu
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ih _ (hτ.comp (Equiv.injective _))
        (by rw [← Finset.image_image, Finset.image_univ_equiv, hτu]), hF τ hτ hτu i j hij,
        hG τ hτ hτu i j hij, neg_smul, smul_neg, neg_neg]
  have hrange : range τ' = range τ := by
    simpa using congrArg (fun s : Finset α ↦ (s : Set α)) (hτ'u.trans hτu.symm)
  let σ : Equiv.Perm (Fin 3) := (Equiv.ofInjective τ' hτ').trans
    ((Equiv.setCongr hrange).trans (Equiv.ofInjective τ hτ).symm)
  have hσ : τ ∘ σ = τ' := funext fun i ↦ by simp [σ, Equiv.apply_ofInjective_symm hτ]
  rw [← hσ]
  exact key σ τ hτ hτu

/-- A finite set can be written out without repetition. -/
theorem exists_injective_image_eq {α : Type*} {s : Finset α} {m : ℕ} (hs : s.card = m) :
    ∃ σ : Fin m → α, Function.Injective σ ∧ Finset.univ.image σ = s := by
  refine ⟨fun i ↦ ((Finset.equivFinOfCardEq hs).symm i : α), Subtype.val_injective.comp
    (Equiv.injective _), Finset.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ Finset.mem_image.2
      ⟨Finset.equivFinOfCardEq hs ⟨x, hx⟩, Finset.mem_univ _, by simp⟩⟩⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  exact Subtype.coe_prop _

/-- The sign in a tetrahedron of an ordered triangle of it: positive when, followed by the fourth
vertex, it is a positive order; zero outside the tetrahedron. -/
def triangleSign (P : E → E → E → E → Prop) (c : X → E) (q : Finset X) (τ : Fin 3 → X) : ℤ :=
  if hd : ∃ d, d ∉ Finset.univ.image τ ∧ q = insert d (Finset.univ.image τ) then
    if P (c (τ 0)) (c (τ 1)) (c (τ 2)) (c hd.choose) then 1 else -1
  else 0

omit [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The sign is read off the fourth vertex. -/
theorem triangleSign_eq {P : E → E → E → E → Prop} {c : X → E} {q : Finset X} {τ : Fin 3 → X}
    {d : X} (hd : d ∉ Finset.univ.image τ) (hq : q = insert d (Finset.univ.image τ)) :
    triangleSign P c q τ = if P (c (τ 0)) (c (τ 1)) (c (τ 2)) (c d) then 1 else -1 := by
  have hex : ∃ d, d ∉ Finset.univ.image τ ∧ q = insert d (Finset.univ.image τ) := ⟨d, hd, hq⟩
  have he : hex.choose = d := by
    have := hex.choose_spec.2.symm.trans hq ▸ Finset.mem_insert_self hex.choose _
    exact (Finset.mem_insert.1 this).resolve_right hex.choose_spec.1
  rw [triangleSign, dif_pos hex, he]

namespace IsCoveredPolyhedron

variable (h : IsCoveredPolyhedron p K K₂ ρ coord)
  {P : E → E → E → E → Prop} (hP : IsTetrahedralOrientation (topFaces h.finite_K 3) P)

include h hP

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- The sign of an ordered triangle changes when two vertices are exchanged. -/
theorem triangleSign_swap {q : Finset X} (hq : q ∈ tetrahedra p K ρ) {τ : Fin 3 → X}
    {i j : Fin 3} (hij : i ≠ j) :
    triangleSign P (coord ∘ p) q (τ ∘ Equiv.swap i j) = -triangleSign P (coord ∘ p) q τ := by
  have him : Finset.univ.image (τ ∘ Equiv.swap i j) = Finset.univ.image τ := by
    rw [← Finset.image_image, Finset.image_univ_equiv]
  by_cases hex : ∃ d, d ∉ Finset.univ.image τ ∧ q = insert d (Finset.univ.image τ)
  · obtain ⟨d, hd, hqd⟩ := hex
    rw [triangleSign_eq (him.symm ▸ hd) (him.symm ▸ hqd), triangleSign_eq hd hqd]
    simp only [Function.comp_apply]
    set a := coord (p (τ 0)) with ha
    set b := coord (p (τ 1)) with hb
    set c := coord (p (τ 2)) with hc
    set e := coord (p d) with he
    have hQ : ({a, b, c, e} : Finset E) ∈ topFaces h.finite_K 3 := by
      rw [mem_topFaces, show ({a, b, c, e} : Finset E) = q.image (coord ∘ p) by
        rw [hqd, Finset.image_insert, Finset.image_image]
        ext x
        simp [Fin.exists_fin_succ, eq_comm, ha, hb, hc, he]
        tauto]
      exact ⟨h.image_coord_mem hq.1,
        by rw [Finset.card_image_of_injOn (h.injOn_coord hq.1), hq.2]⟩
    have hperm : ∀ {x y z : E}, ({x, y, z, e} : Finset E) = {a, b, c, e} →
        ({x, y, z, e} : Finset E) ∈ topFaces h.finite_K 3 := fun hxyz ↦ hxyz ▸ hQ
    have h01 := hP.swap_fst a b c e hQ
    have h12 := hP.swap_mid a b c e hQ
    have hbac : ({b, a, c, e} : Finset E) ∈ topFaces h.finite_K 3 :=
      hperm (by ext; simp; tauto)
    have hbca : ({b, c, a, e} : Finset E) ∈ topFaces h.finite_K 3 :=
      hperm (by ext; simp; tauto)
    have h02 : P c b a e ↔ ¬ P a b c e := by
      rw [hP.swap_fst b c a e hbca, hP.swap_mid b a c e hbac, h01]
      tauto
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, ← ha,
          ← hb, ← hc]
         split_ifs <;> simp_all)
  · rw [triangleSign, triangleSign, dif_neg hex, dif_neg, neg_zero]
    simpa only [him] using hex

omit [T2Space M] [FiniteDimensional ℝ E] hP in
/-- Only finitely many lifted tetrahedra contain a lifted face. -/
theorem finite_setOf_superset {a : Finset X} (ha : a ∈ liftedFaces p K ρ) :
    {q ∈ tetrahedra p K ρ | a ⊆ q}.Finite := by
  refine Set.Finite.of_finite_image (h.finite_K.subset (image_subset_iff.2 fun q hq ↦
    h.image_coord_mem hq.1.1 : Finset.image (coord ∘ p) '' {q ∈ tetrahedra p K ρ | a ⊆ q} ⊆
      K.faces)) fun q hq q' hq' hqq' ↦ ?_
  exact (h.exists_unique_above ha (h.image_coord_mem hq'.1.1)
    (Finset.image_subset_image hq'.2)).unique ⟨hq.1.1, hq.2, hqq'⟩ ⟨hq'.1.1, hq'.2, rfl⟩

omit [T2Space M] hP in
/-- A lifted triangle with no vertex over the outside lies in exactly two lifted tetrahedra. -/
theorem exists_two_tetrahedra {u : Finset X} (hu : u ∈ liftedFaces p K ρ) (hcard : u.card = 3)
    (hin : ∀ v ∈ u, p v ∉ outside K ρ) :
    ∃ q₁ q₂, q₁ ≠ q₂ ∧ {q ∈ tetrahedra p K ρ | u ⊆ q} = {q₁, q₂} := by
  set b := u.image (coord ∘ p)
  have hb : b ∈ K.faces := h.image_coord_mem hu
  have hbc : b.card = 3 := by rw [Finset.card_image_of_injOn (h.injOn_coord hu), hcard]
  obtain ⟨y, hy⟩ := openFace_nonempty (K.nonempty_of_mem_faces hb)
  have hyK := openFace_subset_space hb hy
  obtain ⟨U, f, hf, hyU⟩ := h.manifold y hyK
  have hyb : y ∉ plBoundary 3 K.space := by
    intro hyb
    obtain ⟨s, hs, σ, hσ, hsu⟩ := hu
    have hbs : b = s := by
      simp only [b, hsu]
      exact h.image_coord (h.subset hs) hσ
    rw [hbs] at hy
    have hy' := openFace_subset_convexHull s hy
    obtain ⟨w, hw⟩ := K.nonempty_of_mem_faces hs
    have hyo : p (σ y) ∈ outside K ρ := by
      rintro ⟨x, hx, hxy⟩
      rw [hσ.2 y hy'] at hxy
      rw [h.injOn (h.space_subset hx.1) (h.space_subset hyK) hxy] at hx
      exact hx.2 hyb
    exact hin (σ w) (hsu ▸ Finset.mem_image_of_mem σ hw)
      (connectedComponentIn_subset (p ⁻¹' outside K ρ) _ (h.vertex_mem_component hs hσ hy hyo hw))
  obtain ⟨h₁, h₂, hiff⟩ := card_filter_topFaces h.finite_K hf hb hbc hy hyU
  have htwo : ((topFaces h.finite_K 3).filter (b ⊆ ·)).card = 2 := by
    rcases (show ((topFaces h.finite_K 3).filter (b ⊆ ·)).card = 1 ∨
      ((topFaces h.finite_K 3).filter (b ⊆ ·)).card = 2 by omega) with h' | h'
    · exact absurd (hiff.1 h') hyb
    · exact h'
  obtain ⟨b₁, b₂, hne, hb₁₂⟩ := Finset.card_eq_two.1 htwo
  have hmem : ∀ {x}, x ∈ ({b₁, b₂} : Finset (Finset E)) →
      ∃ q ∈ tetrahedra p K ρ, u ⊆ q ∧ q.image (coord ∘ p) = x := by
    intro x hx
    rw [← hb₁₂, Finset.mem_filter, mem_topFaces] at hx
    obtain ⟨q, hq, huq, hqx⟩ := (h.exists_unique_above hu hx.1.1 hx.2).exists
    refine ⟨q, ⟨hq, ?_⟩, huq, hqx⟩
    rw [← Finset.card_image_of_injOn (h.injOn_coord hq), hqx, hx.1.2]
  obtain ⟨q₁, hq₁, huq₁, hi₁⟩ := hmem (Finset.mem_insert_self b₁ _)
  obtain ⟨q₂, hq₂, huq₂, hi₂⟩ := hmem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂))
  refine ⟨q₁, q₂, fun e ↦ hne (hi₁.symm.trans (e ▸ hi₂)), Set.ext fun q ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hq, huq⟩
    have hmemb : q.image (coord ∘ p) ∈ (topFaces h.finite_K 3).filter (b ⊆ ·) :=
      Finset.mem_filter.2 ⟨(mem_topFaces h.finite_K).2 ⟨h.image_coord_mem hq.1,
        by rw [Finset.card_image_of_injOn (h.injOn_coord hq.1), hq.2]⟩,
        Finset.image_subset_image huq⟩
    rw [hb₁₂, Finset.mem_insert, Finset.mem_singleton] at hmemb
    rcases hmemb with e | e
    · exact Or.inl ((h.exists_unique_above hu (h.image_coord_mem hq₁.1)
        (Finset.image_subset_image huq₁)).unique ⟨hq.1, huq, e.trans hi₁.symm⟩ ⟨hq₁.1, huq₁, rfl⟩)
    · exact Or.inr ((h.exists_unique_above hu (h.image_coord_mem hq₂.1)
        (Finset.image_subset_image huq₂)).unique ⟨hq.1, huq, e.trans hi₂.symm⟩ ⟨hq₂.1, huq₂, rfl⟩)
  · rintro (rfl | rfl)
    exacts [⟨hq₁, huq₁⟩, ⟨hq₂, huq₂⟩]

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- The faces of an ordered tetrahedron have alternating signs in it. -/
theorem triangleSign_succAbove {q : Finset X} (hq : q ∈ tetrahedra p K ρ) {b : Fin 4 → X}
    (hb : Function.Injective b) (hbq : Finset.univ.image b = q) (i : Fin 4) :
    triangleSign P (coord ∘ p) q (b ∘ i.succAbove) =
      -(if P (coord (p (b 0))) (coord (p (b 1))) (coord (p (b 2))) (coord (p (b 3)))
        then (1 : ℤ) else -1) * (-1) ^ (i : ℕ) := by
  have him : Finset.univ.image (b ∘ i.succAbove) = q.erase (b i) := by
    rw [← Finset.image_image, Fin.image_succAbove_univ, Finset.compl_singleton,
      Finset.image_erase hb, hbq]
  rw [triangleSign_eq (d := b i) (by rw [him]; exact Finset.notMem_erase _ _)
    (by rw [him, Finset.insert_erase (hbq ▸ Finset.mem_image_of_mem b (Finset.mem_univ i))])]
  set x := fun j ↦ coord (p (b j))
  have hperm : ∀ {y₀ y₁ y₂ y₃ : E}, ({y₀, y₁, y₂, y₃} : Finset E) = {x 0, x 1, x 2, x 3} →
      ({y₀, y₁, y₂, y₃} : Finset E) ∈ topFaces h.finite_K 3 := by
    intro y₀ y₁ y₂ y₃ e
    rw [e, mem_topFaces, show ({x 0, x 1, x 2, x 3} : Finset E) = q.image (coord ∘ p) by
      rw [← hbq, Finset.image_image]
      ext y
      simp [x, Fin.exists_fin_succ, eq_comm]]
    exact ⟨h.image_coord_mem hq.1,
      by rw [Finset.card_image_of_injOn (h.injOn_coord hq.1), hq.2]⟩
  have key : ∀ {f g : Prop}, (f ↔ ¬g) →
      (if f then (1 : ℤ) else -1) = -(if g then 1 else -1) := fun hfg ↦ by
    split_ifs <;> simp_all
  have e₁ := hP.swap_last (x 0) (x 1) (x 2) (x 3) (hperm rfl)
  have e₂ := hP.swap_mid (x 0) (x 1) (x 2) (x 3) (hperm rfl)
  have e₃ := hP.swap_last (x 0) (x 2) (x 1) (x 3) (hperm (by ext; simp; tauto))
  have e₄ := hP.swap_fst (x 0) (x 1) (x 2) (x 3) (hperm rfl)
  have e₅ := hP.swap_mid (x 1) (x 0) (x 2) (x 3) (hperm (by ext; simp; tauto))
  have e₆ := hP.swap_last (x 1) (x 2) (x 0) (x 3) (hperm (by ext; simp; tauto))
  fin_cases i
  · change (if P (x 1) (x 2) (x 3) (x 0) then (1 : ℤ) else -1) =
      -(if P (x 0) (x 1) (x 2) (x 3) then 1 else -1) * (-1) ^ 0
    rw [key (g := P (x 0) (x 1) (x 2) (x 3)) (by rw [e₆, e₅, e₄, not_not]), pow_zero, mul_one]
  · change (if P (x 0) (x 2) (x 3) (x 1) then (1 : ℤ) else -1) =
      -(if P (x 0) (x 1) (x 2) (x 3) then 1 else -1) * (-1) ^ 1
    simp [e₃, e₂]
  · change (if P (x 0) (x 1) (x 3) (x 2) then (1 : ℤ) else -1) =
      -(if P (x 0) (x 1) (x 2) (x 3) then 1 else -1) * (-1) ^ 2
    rw [key e₁, neg_one_sq, mul_one]
  · change (if P (x 0) (x 1) (x 2) (x 3) then (1 : ℤ) else -1) =
      -(if P (x 0) (x 1) (x 2) (x 3) then 1 else -1) * (-1) ^ 3
    simp [pow_succ]

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- An ordered triangle has opposite signs in the two lifted tetrahedra on it. -/
theorem triangleSign_eq_neg {q₁ q₂ : Finset X} (hq₁ : q₁ ∈ tetrahedra p K ρ)
    (hq₂ : q₂ ∈ tetrahedra p K ρ) (hne : q₁ ≠ q₂) {σ : Fin 3 → X} (hσ : Function.Injective σ)
    (hu : Finset.univ.image σ ∈ liftedFaces p K ρ) (h₁ : Finset.univ.image σ ⊆ q₁)
    (h₂ : Finset.univ.image σ ⊆ q₂) :
    triangleSign P (coord ∘ p) q₂ σ = -triangleSign P (coord ∘ p) q₁ σ := by
  have hcard : (Finset.univ.image σ).card + 1 = 4 := by
    rw [Finset.card_image_of_injective _ hσ]; rfl
  obtain ⟨d₁, hd₁, hqd₁⟩ := Finset.exists_eq_insert_iff.2 ⟨h₁, by rw [hcard, hq₁.2]⟩
  obtain ⟨d₂, hd₂, hqd₂⟩ := Finset.exists_eq_insert_iff.2 ⟨h₂, by rw [hcard, hq₂.2]⟩
  rw [triangleSign_eq hd₂ hqd₂.symm, triangleSign_eq hd₁ hqd₁.symm]
  have hQ : ∀ {q : Finset X} {d : X}, q ∈ tetrahedra p K ρ →
      insert d (Finset.univ.image σ) = q → ({coord (p (σ 0)), coord (p (σ 1)), coord (p (σ 2)),
        coord (p d)} : Finset E) ∈ topFaces h.finite_K 3 := by
    intro q d hq hqd
    rw [mem_topFaces, show ({coord (p (σ 0)), coord (p (σ 1)), coord (p (σ 2)),
        coord (p d)} : Finset E) = q.image (coord ∘ p) by
      rw [← hqd, Finset.image_insert, Finset.image_image]
      ext y
      simp [Fin.exists_fin_succ, eq_comm]
      tauto]
    exact ⟨h.image_coord_mem hq.1,
      by rw [Finset.card_image_of_injOn (h.injOn_coord hq.1), hq.2]⟩
  have hcd : coord (p d₁) ≠ coord (p d₂) := fun e ↦ hne <|
    (h.exists_unique_above hu (h.image_coord_mem hq₂.1) (Finset.image_subset_image h₂)).unique
      ⟨hq₁.1, h₁, by rw [← hqd₁, ← hqd₂]; simp [Finset.image_insert, e]⟩ ⟨hq₂.1, h₂, rfl⟩
  have := hP.opposite _ _ _ _ _ (hQ hq₁ hqd₁) (hQ hq₂ hqd₂) hcd
  simp only [Function.comp_apply]
  split_ifs <;> tauto

end IsCoveredPolyhedron

end Canon.SphereTheorem
