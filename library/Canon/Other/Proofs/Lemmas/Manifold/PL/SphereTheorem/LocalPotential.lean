import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.LinkCycle
import Canon.Other.Proofs.Lemmas.Manifold.PL.LinkEuler
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.TriangleSign

/-!
# Local potentials of cycles of lifted triangles

An orientation of the tetrahedra of a covered polyhedron turns an integral cycle of lifted
triangles into a jump across triangles. At a vertex off the outside the jump has a potential: the
edges opposite the vertex form a cycle in its link, a sphere, so they bound a chain there.

## Main results

* `Canon.SphereTheorem.IsCoveredPolyhedron.exists_local_potential`: the potential at a vertex.
-/

open Set Topology Geometry
open scoped Manifold Classical

noncomputable section

namespace Canon.SphereTheorem

open TriangleSurface (IsTetrahedralOrientation)

variable {M X E : Type*} [TopologicalSpace M] [TopologicalSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]
  {p : X → M} {K K₂ : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}

/-- The coefficient at a directed pair `(a, b)` below of the rotation of an ordered triangle that
starts at `v`: the edge opposite `v` in it, counted with its direction. -/
def linkCoefficient (c : X → E) (v : X) (a b : E) (σ : Fin 3 → X) : ℤ :=
  (if σ 0 = v then (if a = c (σ 1) ∧ b = c (σ 2) then 1 else 0) -
    (if a = c (σ 2) ∧ b = c (σ 1) then 1 else 0) else 0) +
  (if σ 1 = v then (if a = c (σ 2) ∧ b = c (σ 0) then 1 else 0) -
    (if a = c (σ 0) ∧ b = c (σ 2) then 1 else 0) else 0) +
  (if σ 2 = v then (if a = c (σ 0) ∧ b = c (σ 1) then 1 else 0) -
    (if a = c (σ 1) ∧ b = c (σ 0) then 1 else 0) else 0)

omit [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The coefficient changes sign when the pair or the triangle is turned round. -/
theorem linkCoefficient_swap (c : X → E) (v : X) (a b : E) (σ : Fin 3 → X) :
    linkCoefficient c v b a σ = -linkCoefficient c v a b σ ∧
      ∀ i j : Fin 3, i ≠ j →
        linkCoefficient c v a b (σ ∘ Equiv.swap i j) = -linkCoefficient c v a b σ := by
  let T : E → E → X → X → X → ℤ := fun a b x x' x'' ↦
    if x = v then (if a = c x' ∧ b = c x'' then 1 else 0) - (if a = c x'' ∧ b = c x' then 1 else 0)
    else 0
  have hT : ∀ a b σ, linkCoefficient c v a b σ =
      T a b (σ 0) (σ 1) (σ 2) + T a b (σ 1) (σ 2) (σ 0) + T a b (σ 2) (σ 0) (σ 1) :=
    fun _ _ _ ↦ rfl
  have hab : ∀ x x' x'', T b a x x' x'' = -T a b x x' x'' := fun x x' x'' ↦ by
    simp only [T, and_comm (a := b = c x'), and_comm (a := b = c x'')]
    split_ifs <;> ring
  have hrev : ∀ x x' x'', T a b x x'' x' = -T a b x x' x'' := fun x x' x'' ↦ by
    by_cases hx : x = v <;> simp [T, hx]
  refine ⟨?_, fun i j hij ↦ ?_⟩
  · simp only [hT, hab]
    ring
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp [hT, Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne]
         linarith [hrev (σ 0) (σ 1) (σ 2), hrev (σ 1) (σ 2) (σ 0), hrev (σ 2) (σ 0) (σ 1)])

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- An edge of a surface has no triangle but two given ones on it. -/
theorem eq_or_eq_of_edge_subset {T : Finset (Finset E)} (hT : TriangleSurface.IsSurface T)
    {a b c c' x : E} (hc : ({a, b, c} : Finset E) ∈ T) (hc' : ({a, b, c'} : Finset E) ∈ T)
    (hne : c ≠ c') (hx : ({a, b, x} : Finset E) ∈ T) : x = c ∨ x = c' := by
  by_contra! hxc
  have hd : ∀ {z : E}, ({a, b, z} : Finset E) ∈ T → a ≠ b ∧ z ≠ a ∧ z ≠ b := fun {z} hz ↦ by
    have h3 := hT.card_eq _ hz
    have small : ∀ x y : E, ({a, b, z} : Finset E) ⊆ {x, y} → False := fun x y hs ↦ by
      have := (Finset.card_le_card hs).trans Finset.card_le_two
      omega
    refine ⟨fun e ↦ small b z ?_, fun e ↦ small a b ?_, fun e ↦ small a b ?_⟩ <;>
      simp [e, Finset.subset_iff]
  obtain ⟨hab, hca, hcb⟩ := hd hc
  obtain ⟨-, hxa, hxb⟩ := hd hx
  have hedge : ({a, b} : Finset E) ∈ TriangleSurface.edges T :=
    TriangleSurface.mem_edges.2 ⟨Finset.card_pair hab, _, hc, by simp [Finset.subset_iff]⟩
  have hsub : ({{a, b, x}, {a, b, c}, {a, b, c'}} : Finset (Finset E)) ⊆
      T.filter fun t ↦ ({a, b} : Finset E) ⊆ t := by
    simp [Finset.subset_iff, hx, hc, hc']
  have hdiff : ∀ {z z' : E}, z ≠ a → z ≠ b → z ≠ z' →
      ({a, b, z} : Finset E) ≠ {a, b, z'} := fun {z z'} h₁ h₂ h₃ e ↦ by
    have := e ▸ (show z ∈ ({a, b, z} : Finset E) by simp)
    simp [h₁, h₂, h₃] at this
  have hthree := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem, Finset.card_pair] at hthree
  · exact absurd (hthree.trans (hT.degree_le _ hedge)) (by omega)
  · exact hdiff hca hcb hne
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hdiff hxa hxb hxc.1, hdiff hxa hxb hxc.2⟩

namespace IsCoveredPolyhedron

variable (h : IsCoveredPolyhedron p K K₂ ρ coord)

include h

omit [T2Space M] in
/-- The edges opposite an inner vertex in a cycle of lifted triangles form a cycle of the link
below, which is a sphere, so they bound a chain of its triangles. -/
theorem exists_link_chain {ι : Type*} [Fintype ι] (τ : ι → Fin 3 → X)
    (hτ : ∀ t, Function.Injective (τ t) → Finset.univ.image (τ t) ∈ liftedFaces p K ρ)
    (hcycle : ∀ f : X → X → ℤ, (∀ a b, f b a = -f a b) →
      ∑ t, (f (τ t 1) (τ t 2) + f (τ t 2) (τ t 0) + f (τ t 0) (τ t 1)) = 0)
    {v : X} (hv : p v ∉ outside K ρ) {q₀ : Finset X} (hq₀ : q₀ ∈ tetrahedra p K ρ)
    (hvq₀ : v ∈ q₀) :
    TriangleSurface.IsSurface (linkTriangles h.finite_K (coord (p v))) ∧
      ∃ w : E → E → E → ℤ, (∀ a b c, w b a c = -w a b c) ∧ (∀ a b c, w a c b = -w a b c) ∧
        (∀ a b c, w a b c ≠ 0 →
          ({a, b, c} : Finset E) ∈ linkTriangles h.finite_K (coord (p v))) ∧
        ∀ a b, (∑ t, if Function.Injective (τ t) then linkCoefficient (coord ∘ p) v a b (τ t)
            else 0) =
          ∑ c ∈ TriangleSurface.vertices (linkTriangles h.finite_K (coord (p v))), w a b c := by
  set y := coord (p v) with hy
  have hy₀ : ({y} : Finset E) ∈ K.faces := K.down_closed (h.image_coord_mem hq₀.1)
    (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem (coord ∘ p) hvq₀))
    (Finset.singleton_nonempty y)
  have hyb : y ∉ plBoundary 3 K.space := by
    obtain ⟨x, hx, hxv⟩ := not_not.1 hv
    rw [hy, ← hxv, h.coord_apply x (h.space_subset hx.1)]
    exact hx.2
  obtain ⟨U, f, hf, hyU⟩ := h.manifold y
    (SimplicialComplex.convexHull_subset_space hy₀ (by simp))
  set L := linkTriangles h.finite_K y
  obtain ⟨hLs, hLc⟩ := isSurface_linkTriangles h.finite_K hf hy₀ hyU
  have hχ : TriangleSurface.eulerChar L = 2 := by
    rw [eulerChar_linkTriangles h.finite_K hf hy₀ hyU, if_neg hyb]
  let z : E → E → ℤ := fun a b ↦
    ∑ t, if Function.Injective (τ t) then linkCoefficient (coord ∘ p) v a b (τ t) else 0
  -- the two edges at `v` of a triangle through it span an edge of the link
  have link : ∀ {t : ι} {a b : X}, Function.Injective (τ t) →
      Finset.univ.image (τ t) = {v, a, b} → ∃ r ∈ L, ({coord (p a), coord (p b)} : Finset E) ⊆ r ∧
        ({coord (p a), coord (p b)} : Finset E).card = 2 := by
    intro t a b hinj him
    have hl := hτ t hinj
    have hcard : (Finset.univ.image (τ t)).card = 3 := by
      rw [Finset.card_image_of_injective _ hinj]; rfl
    have hface := h.image_coord_mem hl
    have hcard' : ((Finset.univ.image (τ t)).image (coord ∘ p)).card = 3 := by
      rw [Finset.card_image_of_injOn (h.injOn_coord hl), hcard]
    rw [him, Finset.image_insert, Finset.image_insert, Finset.image_singleton] at hface hcard'
    simp only [Function.comp_apply, ← hy] at hface hcard'
    obtain ⟨r, hr, hsr⟩ := exists_facet_superset h.finite_K hface
    have hyr : y ∈ r := hsr (Finset.mem_insert_self _ _)
    have hrc := card_facet h.finite_K hf (show y ∈ openFace {y} by simp [openFace_singleton]) hyU
      hr (Finset.singleton_subset_iff.2 hyr)
    have hny : y ∉ ({coord (p a), coord (p b)} : Finset E) := fun hm ↦ by
      rw [Finset.insert_eq_self.2 hm] at hcard'
      have := Finset.card_le_two (a := coord (p a)) (b := coord (p b))
      omega
    refine ⟨r.erase y, (mem_linkTriangles h.finite_K).2 ⟨Finset.notMem_erase y r,
      by rw [Finset.insert_erase hyr]; exact hr.1, by
        rw [Finset.card_erase_of_mem hyr, hrc]⟩, fun x hx ↦ Finset.mem_erase.2
      ⟨fun e ↦ hny (e ▸ hx), hsr (Finset.mem_insert_of_mem hx)⟩, ?_⟩
    have := Finset.card_insert_of_notMem hny
    omega
  have him : ∀ σ : Fin 3 → X, Finset.univ.image σ = {σ 0, σ 1, σ 2} := fun σ ↦ by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  have him₁ : ∀ σ : Fin 3 → X, Finset.univ.image σ = {σ 1, σ 2, σ 0} := fun σ ↦ by
    rw [him σ]; ext; simp; tauto
  have him₂ : ∀ σ : Fin 3 → X, Finset.univ.image σ = {σ 2, σ 0, σ 1} := fun σ ↦ by
    rw [him σ]; ext; simp; tauto
  have hsupp : ∀ a b, z a b ≠ 0 → ({a, b} : Finset E) ∈ TriangleSurface.edges L := by
    intro a b hz
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨hinj, hrot⟩ := ite_ne_right_iff.1 ht
    have key : ∀ {x x'}, Finset.univ.image (τ t) = {v, x, x'} →
        ((a = coord (p x) ∧ b = coord (p x')) ∨ (a = coord (p x') ∧ b = coord (p x))) →
          ({a, b} : Finset E) ∈ TriangleSurface.edges L := by
      intro x x' himg hab
      obtain ⟨r, hr, hsub, hc2⟩ := link hinj himg
      have hab' : ({a, b} : Finset E) = {coord (p x), coord (p x')} := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [rfl, Finset.pair_comm _ _]
      rw [hab']
      exact TriangleSurface.mem_edges.2 ⟨hc2, r, hr, hsub⟩
    by_contra hedge
    refine hrot ?_
    have zero : ∀ {i : X} {x x' : X}, (i = v → Finset.univ.image (τ t) = {v, x, x'}) →
        (if i = v then (if a = coord (p x) ∧ b = coord (p x') then (1 : ℤ) else 0) -
          (if a = coord (p x') ∧ b = coord (p x) then 1 else 0) else 0) = 0 := by
      intro i x x' himg
      by_cases hi : i = v
      · rw [if_pos hi, if_neg fun hh ↦ hedge (key (himg hi) (Or.inl hh)),
          if_neg fun hh ↦ hedge (key (himg hi) (Or.inr hh)), sub_zero]
      · exact if_neg hi
    simp only [linkCoefficient, Function.comp_apply]
    rw [zero fun e ↦ by rw [him, e], zero fun e ↦ by rw [him₁, e], zero fun e ↦ by rw [him₂, e]]
    rfl
  have hzcycle : ∀ a ∈ TriangleSurface.vertices L,
      ∑ b ∈ TriangleSurface.vertices L, z a b = 0 := by
    intro a _
    let g : X → X → ℤ := fun x x' ↦ (if x = v ∧ a = coord (p x') then 1 else 0) -
      (if x' = v ∧ a = coord (p x) then 1 else 0)
    have gg : ∀ x x', g x' x = -g x x' := fun _ _ ↦ (neg_sub _ _).symm
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun t _ ↦ ?_) (hcycle g gg)
    by_cases hinj : Function.Injective (τ t)
    · have hδ : ∀ {x x'}, Finset.univ.image (τ t) = {v, x, x'} →
          ∑ b ∈ TriangleSurface.vertices L,
            ((if a = coord (p x) ∧ b = coord (p x') then (1 : ℤ) else 0) -
              (if a = coord (p x') ∧ b = coord (p x) then 1 else 0)) =
            (if a = coord (p x) then 1 else 0) - (if a = coord (p x') then 1 else 0) := by
        intro x x' himg
        obtain ⟨r, hr, hsub, -⟩ := link hinj himg
        have hx : coord (p x) ∈ TriangleSurface.vertices L :=
          TriangleSurface.mem_vertices.2 ⟨r, hr, hsub (by simp)⟩
        have hx' : coord (p x') ∈ TriangleSurface.vertices L :=
          TriangleSurface.mem_vertices.2 ⟨r, hr, hsub (by simp)⟩
        simp only [Finset.sum_sub_distrib, ite_and]
        split_ifs <;> simp [hx, hx']
      have h01 : τ t 0 ≠ τ t 1 := fun e ↦ absurd (hinj e) (by decide)
      have h02 : τ t 0 ≠ τ t 2 := fun e ↦ absurd (hinj e) (by decide)
      have h12 : τ t 1 ≠ τ t 2 := fun e ↦ absurd (hinj e) (by decide)
      simp only [if_pos hinj, linkCoefficient, Function.comp_apply, Finset.sum_add_distrib,
        Finset.sum_ite_irrel, Finset.sum_const_zero]
      by_cases h₀ : τ t 0 = v
      · have h₁ : τ t 1 ≠ v := fun e ↦ h01 (h₀.trans e.symm)
        have h₂ : τ t 2 ≠ v := fun e ↦ h02 (h₀.trans e.symm)
        rw [if_pos h₀, hδ (by rw [him, h₀]), if_neg h₁, if_neg h₂]
        simp [g, h₀, h₁, h₂]
        ring
      by_cases h₁ : τ t 1 = v
      · have h₂ : τ t 2 ≠ v := fun e ↦ h12 (h₁.trans e.symm)
        rw [if_neg h₀, if_pos h₁, hδ (by rw [him₁, h₁]), if_neg h₂]
        simp [g, h₀, h₁, h₂]
        ring
      by_cases h₂ : τ t 2 = v
      · rw [if_neg h₀, if_neg h₁, if_pos h₂, hδ (by rw [him₂, h₂])]
        simp [g, h₀, h₁, h₂]
        ring
      simp [g, h₀, h₁, h₂]
    · simp only [if_neg hinj, Finset.sum_const_zero]
      simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, he, hne⟩ := hinj
      have heq : τ t 0 = τ t 1 ∨ τ t 1 = τ t 2 ∨ τ t 0 = τ t 2 := by
        fin_cases i <;> fin_cases j <;> first
          | exact absurd rfl hne
          | exact Or.inl he
          | exact Or.inl he.symm
          | exact Or.inr (Or.inl he)
          | exact Or.inr (Or.inl he.symm)
          | exact Or.inr (Or.inr he)
          | exact Or.inr (Or.inr he.symm)
      rcases heq with e | e | e
      · rw [e]
        linarith [gg (τ t 1) (τ t 1), gg (τ t 1) (τ t 2)]
      · rw [e]
        linarith [gg (τ t 2) (τ t 2), gg (τ t 2) (τ t 0)]
      · rw [e]
        linarith [gg (τ t 2) (τ t 2), gg (τ t 1) (τ t 2)]
  obtain ⟨w, hw₁, hw₂, hwT, hw⟩ := TriangleSurface.exists_eq_sum_of_cycle hLs hLc hχ z
    (fun a b ↦ by
      simp only [z, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by
        simp [(linkCoefficient_swap (coord ∘ p) v a b (τ t)).1, apply_ite Neg.neg])
    hsupp hzcycle
  exact ⟨hLs, w, hw₁, hw₂, hwT, hw⟩

variable {P : E → E → E → E → Prop} (hP : IsTetrahedralOrientation (topFaces h.finite_K 3) P)

include hP

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- An ordered triangle enters the jump at the triangle `{v, a, b}` with the coefficient of its
edge opposite `v` at the pair below `(a, b)`, times the sign of `(a, b, v, d')`. -/
theorem sign_eq_mul_linkCoefficient {σ : Fin 3 → X}
    (hσ : Function.Injective σ → Finset.univ.image σ ∈ liftedFaces p K ρ) {v a b d' : X}
    (hul : ({v, a, b} : Finset X) ∈ liftedFaces p K ρ) (hab : a ≠ b) (hva : v ≠ a) (hvb : v ≠ b)
    {q' : Finset X} (hq' : q' ∈ tetrahedra p K ρ) (hd' : d' ∉ ({v, a, b} : Finset X))
    (hqd' : insert d' {v, a, b} = q') :
    (if Finset.univ.image σ = {v, a, b} then triangleSign P (coord ∘ p) q' σ else 0) =
      -(if P (coord (p a)) (coord (p b)) (coord (p d')) (coord (p v)) then (1 : ℤ) else -1) *
        (if Function.Injective σ then
          linkCoefficient (coord ∘ p) v (coord (p a)) (coord (p b)) σ else 0) := by
  have him : ∀ σ : Fin 3 → X, Finset.univ.image σ = {σ 0, σ 1, σ 2} := fun σ ↦ by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  have hσ₀ : Function.Injective ![v, a, b] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [hab, hab.symm, hva, hva.symm, hvb, hvb.symm] at hij ⊢
  have him₀ : Finset.univ.image ![v, a, b] = {v, a, b} := him _
  have hcab : coord (p a) ≠ coord (p b) := fun e ↦ hab <|
    h.injOn_coord hul (by simp) (by simp) e
  by_cases himt : Finset.univ.image σ = {v, a, b}
  · have hcard : ({v, a, b} : Finset X).card = 3 := by
      rw [← him₀, Finset.card_image_of_injective _ hσ₀]; rfl
    have hinj : Function.Injective σ := fun i j hij ↦ by
      have hcard' : (Finset.univ.image σ).card = (Finset.univ : Finset (Fin 3)).card := by
        rw [himt, hcard]; rfl
      exact Finset.card_image_iff.1 hcard' (Finset.mem_coe.2 (Finset.mem_univ i))
        (Finset.mem_coe.2 (Finset.mem_univ j)) hij
    have hswap := fun (τ : Fin 3 → X) (_ : Function.Injective τ)
      (_ : Finset.univ.image τ = {v, a, b}) i j hij ↦
        (linkCoefficient_swap (coord ∘ p) v (coord (p a)) (coord (p b)) τ).2 i j hij
    have hR₀ : linkCoefficient (coord ∘ p) v (coord (p a)) (coord (p b)) ![v, a, b] = 1 := by
      simp [linkCoefficient, hva.symm, hvb.symm, hcab]
    have hεR := smul_eq_smul_of_image_eq
      (fun τ _ _ _ _ hij ↦ h.triangleSign_swap hP hq' hij) hswap hσ₀ him₀ hinj himt
    have hRR := smul_eq_smul_of_image_eq hswap hswap hσ₀ him₀ hinj himt
    rw [hR₀, smul_eq_mul, smul_eq_mul, mul_one] at hRR hεR
    have hε₀ : triangleSign P (coord ∘ p) q' ![v, a, b] =
        -(if P (coord (p a)) (coord (p b)) (coord (p d')) (coord (p v)) then (1 : ℤ) else -1) := by
      rw [triangleSign_eq (d := d') (him₀.symm ▸ hd') (him₀.symm ▸ hqd'.symm)]
      have hQ : ({coord (p a), coord (p b), coord (p d'), coord (p v)} : Finset E) ∈
          topFaces h.finite_K 3 := by
        rw [mem_topFaces, show ({coord (p a), coord (p b), coord (p d'), coord (p v)} : Finset E) =
          q'.image (coord ∘ p) by
            rw [← hqd', Finset.image_insert, Finset.image_insert, Finset.image_insert,
              Finset.image_singleton]
            ext x
            simp only [Function.comp_apply, Finset.mem_insert, Finset.mem_singleton]
            tauto]
        exact ⟨h.image_coord_mem hq'.1,
          by rw [Finset.card_image_of_injOn (h.injOn_coord hq'.1), hq'.2]⟩
      have e₃ := hP.swap_last _ _ _ _ hQ
      have hQ' : ({coord (p a), coord (p b), coord (p v), coord (p d')} : Finset E) ∈
          topFaces h.finite_K 3 := by
        rwa [Finset.pair_comm (coord (p v))]
      have e₂ := hP.swap_mid _ _ _ _ hQ'
      have e₁ := hP.swap_fst (coord (p a)) (coord (p v)) (coord (p b)) (coord (p d'))
        (by rwa [Finset.insert_comm (coord (p v)) (coord (p b))])
      change (if P (coord (p v)) (coord (p a)) (coord (p b)) (coord (p d')) then (1 : ℤ) else -1) =
        _
      split_ifs <;> tauto
    rw [if_pos himt, if_pos hinj, ← hε₀, ← hεR, mul_assoc, hRR, mul_one]
  · rw [if_neg himt]
    symm
    refine mul_eq_zero_of_right _ (ite_eq_right_iff.2 fun hinj ↦ ?_)
    have hone : ∀ {x x' : X}, Finset.univ.image σ = {v, x, x'} →
        ¬((coord (p a) = coord (p x) ∧ coord (p b) = coord (p x')) ∨
          (coord (p a) = coord (p x') ∧ coord (p b) = coord (p x))) := by
      intro x x' himg hab'
      have hvl : ({v} : Finset X) ∈ liftedFaces p K ρ :=
        down_closed hul (by simp) (Finset.singleton_nonempty v)
      refine himt ((h.exists_unique_above hvl (h.image_coord_mem hul)
        (Finset.image_subset_image (by simp))).unique
        ⟨hσ hinj, by rw [himg]; simp, ?_⟩ ⟨hul, by simp, rfl⟩)
      rw [himg]
      simp only [Finset.image_insert, Finset.image_singleton, Function.comp_apply]
      rcases hab' with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · rw [e₁, e₂]
      · rw [e₁, e₂, Finset.pair_comm]
    have zero : ∀ {i x x' : X}, (i = v → Finset.univ.image σ = {v, x, x'}) →
        (if i = v then
          (if coord (p a) = coord (p x) ∧ coord (p b) = coord (p x') then (1 : ℤ) else 0) -
          (if coord (p a) = coord (p x') ∧ coord (p b) = coord (p x) then 1 else 0) else 0)
            = 0 := by
      intro i x x' himg
      by_cases hi : i = v
      · rw [if_pos hi, if_neg fun hh ↦ hone (himg hi) (Or.inl hh),
          if_neg fun hh ↦ hone (himg hi) (Or.inr hh), sub_zero]
      · exact if_neg hi
    simp only [linkCoefficient, Function.comp_apply]
    rw [zero fun e ↦ by rw [him, e], zero fun e ↦ by rw [him, ← e]; ext; simp; tauto,
      zero fun e ↦ by rw [him, ← e]; ext; simp; tauto]
    rfl

omit [T2Space M] in
/-- At an inner vertex the jump of a cycle of lifted triangles has a potential. -/
theorem exists_local_potential {ι : Type*} [Fintype ι] (τ : ι → Fin 3 → X)
    (hτ : ∀ t, Function.Injective (τ t) → Finset.univ.image (τ t) ∈ liftedFaces p K ρ)
    (hcycle : ∀ f : X → X → ℤ, (∀ a b, f b a = -f a b) →
      ∑ t, (f (τ t 1) (τ t 2) + f (τ t 2) (τ t 0) + f (τ t 0) (τ t 1)) = 0)
    {v : X} (hv : p v ∉ outside K ρ) :
    ∃ m : Finset X → ℤ, ∀ q ∈ tetrahedra p K ρ, ∀ q' ∈ tetrahedra p K ρ, (q ∩ q').card = 3 →
      v ∈ q → v ∈ q' → m q' - m q =
        ∑ t, if Finset.univ.image (τ t) = q ∩ q' then triangleSign P (coord ∘ p) q' (τ t)
          else 0 := by
  by_cases hempty : ∃ q ∈ tetrahedra p K ρ, v ∈ q
  swap
  · exact ⟨0, fun q hq _ _ _ hvq _ ↦ absurd ⟨q, hq, hvq⟩ hempty⟩
  obtain ⟨q₀, hq₀, hvq₀⟩ := hempty
  obtain ⟨hLs, w, hw₁, hw₂, hwT, hw⟩ := h.exists_link_chain τ hτ hcycle hv hq₀ hvq₀
  set y := coord (p v) with hy
  set L := linkTriangles h.finite_K y
  let W : (Fin 3 → X) → ℤ := fun σ ↦
    w (coord (p (σ 0))) (coord (p (σ 1))) (coord (p (σ 2)))
  have hW : ∀ σ (i j : Fin 3), i ≠ j → W (σ ∘ Equiv.swap i j) = -W σ := by
    intro σ i j hij
    have h02 : ∀ a b c, w c b a = -w a b c := fun a b c ↦ by
      rw [hw₁ b c a, hw₂ b a c, hw₁ a b c]; ring
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp [W, Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne]
         first
           | exact hw₁ _ _ _
           | exact hw₂ _ _ _
           | exact h02 _ _ _)
  let m : Finset X → ℤ := fun q ↦
    if hσ : ∃ σ : Fin 3 → X, Function.Injective σ ∧ Finset.univ.image σ = q.erase v
      then -(triangleSign P (coord ∘ p) q hσ.choose * W hσ.choose) else 0
  have m_eq : ∀ {q : Finset X} {σ : Fin 3 → X}, q ∈ tetrahedra p K ρ → Function.Injective σ →
      Finset.univ.image σ = q.erase v → m q = -(triangleSign P (coord ∘ p) q σ * W σ) := by
    intro q σ hq hσ hσq
    have hex : ∃ σ : Fin 3 → X, Function.Injective σ ∧ Finset.univ.image σ = q.erase v :=
      ⟨σ, hσ, hσq⟩
    simp only [m, dif_pos hex, ← smul_eq_mul]
    rw [smul_eq_smul_of_image_eq (fun τ _ _ _ _ hij ↦ h.triangleSign_swap hP hq hij)
      (fun τ _ _ _ _ hij ↦ hW τ _ _ hij) hσ hσq hex.choose_spec.1 hex.choose_spec.2]
  have him : ∀ x₀ x₁ x₂ : X, Finset.univ.image ![x₀, x₁, x₂] = {x₀, x₁, x₂} := fun _ _ _ ↦ by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  refine ⟨m, fun q hq q' hq' hu3 hvq hvq' ↦ ?_⟩
  obtain ⟨a, b, hab, hux⟩ : ∃ a b, a ≠ b ∧ (q ∩ q').erase v = {a, b} :=
    Finset.card_eq_two.1 (by rw [Finset.card_erase_of_mem (Finset.mem_inter.2 ⟨hvq, hvq'⟩), hu3])
  have hu : q ∩ q' = {v, a, b} := by
    rw [← Finset.insert_erase (Finset.mem_inter.2 ⟨hvq, hvq'⟩), hux]
  have hva : v ≠ a := fun e ↦ Finset.notMem_erase v (q ∩ q') (by rw [hux, e]; simp)
  have hvb : v ≠ b := fun e ↦ Finset.notMem_erase v (q ∩ q') (by rw [hux, e]; simp)
  obtain ⟨d, hd, hqd⟩ := Finset.exists_eq_insert_iff.2
    ⟨(Finset.inter_subset_left : q ∩ q' ⊆ q), by rw [hu3, hq.2]⟩
  obtain ⟨d', hd', hqd'⟩ := Finset.exists_eq_insert_iff.2
    ⟨(Finset.inter_subset_right : q ∩ q' ⊆ q'), by rw [hu3, hq'.2]⟩
  have hdd' : d ≠ d' := fun e ↦ hd (Finset.mem_inter.2
    ⟨hqd ▸ Finset.mem_insert_self d _, hqd' ▸ e ▸ Finset.mem_insert_self d _⟩)
  have hul : q ∩ q' ∈ liftedFaces p K ρ :=
    down_closed hq.1 Finset.inter_subset_left ⟨v, Finset.mem_inter.2 ⟨hvq, hvq'⟩⟩
  rw [hu] at hd hd' hqd hqd'
  -- the order `(a, b, e)` of a link triangle and the sign with which it enters
  have order : ∀ {r : Finset X} {e : X}, r ∈ tetrahedra p K ρ → e ∉ ({v, a, b} : Finset X) →
      insert e {v, a, b} = r →
      m r = -((if P (coord (p a)) (coord (p b)) (coord (p e)) y then 1 else -1) *
          w (coord (p a)) (coord (p b)) (coord (p e))) ∧
        ({coord (p a), coord (p b), coord (p e), y} : Finset E) ∈ topFaces h.finite_K 3 ∧
        ({coord (p a), coord (p b), coord (p e)} : Finset E) ∈ L := by
    intro r e hr he hre
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    obtain ⟨hev, hea, heb⟩ := he
    have hinj : Function.Injective ![a, b, e] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [hab, hab.symm, hea, heb, Ne.symm hea, Ne.symm heb] at hij ⊢
    have hre' : r = insert v {a, b, e} := by
      rw [← hre]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hv' : v ∉ ({a, b, e} : Finset X) := by simp [hva, hvb, Ne.symm hev]
    have himr : Finset.univ.image ![a, b, e] = r.erase v := by
      rw [him, hre', Finset.erase_insert hv']
    have himc : r.image (coord ∘ p) = insert y {coord (p a), coord (p b), coord (p e)} := by
      rw [hre', Finset.image_insert, Finset.image_insert, Finset.image_insert,
        Finset.image_singleton]
      rfl
    have hrc : (r.image (coord ∘ p)).card = 4 := by
      rw [Finset.card_image_of_injOn (h.injOn_coord hr.1), hr.2]
    have hny : y ∉ ({coord (p a), coord (p b), coord (p e)} : Finset E) := fun hm ↦ by
      rw [himc, Finset.insert_eq_self.2 hm] at hrc
      have := Finset.card_le_three (a := coord (p a)) (b := coord (p b)) (c := coord (p e))
      omega
    have hfour : ({coord (p a), coord (p b), coord (p e), y} : Finset E) =
        r.image (coord ∘ p) := by
      rw [himc]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    refine ⟨?_, ?_, (mem_linkTriangles h.finite_K).2 ⟨hny, himc ▸ h.image_coord_mem hr.1, ?_⟩⟩
    · rw [m_eq hr hinj himr, triangleSign_eq (d := v) (himr ▸ Finset.notMem_erase v r)
        (by rw [himr, Finset.insert_erase (hre'.symm ▸ Finset.mem_insert_self v _)])]
      rfl
    · rw [mem_topFaces, hfour]
      exact ⟨h.image_coord_mem hr.1, hrc⟩
    · rw [himc, Finset.card_insert_of_notMem hny] at hrc
      omega
  obtain ⟨hmq, hQd, hLd⟩ := order hq hd hqd
  obtain ⟨hmq', hQd', hLd'⟩ := order hq' hd' hqd'
  have hne : coord (p d) ≠ coord (p d') := fun e ↦ hdd' <| by
    have := (h.exists_unique_above hul (h.image_coord_mem hq'.1)
      (Finset.image_subset_image Finset.inter_subset_right)).unique
      ⟨hq.1, Finset.inter_subset_left, by
        rw [← hqd, ← hqd']
        simp [Finset.image_insert, e]⟩ ⟨hq'.1, Finset.inter_subset_right, rfl⟩
    rw [← hqd, ← hqd'] at this
    exact (Finset.mem_insert.1 (this ▸ Finset.mem_insert_self d _)).resolve_right hd
  have hflip : P (coord (p a)) (coord (p b)) (coord (p d')) y ↔
      ¬ P (coord (p a)) (coord (p b)) (coord (p d)) y := by
    have e₁ := hP.swap_last _ _ _ _ hQd
    have e₂ := hP.swap_last _ _ _ _ hQd'
    have hmove : ∀ {e}, ({coord (p a), coord (p b), coord (p e), y} : Finset E) ∈
        topFaces h.finite_K 3 → ({coord (p a), coord (p b), y, coord (p e)} : Finset E) ∈
        topFaces h.finite_K 3 := fun {e} he ↦ by
      rwa [Finset.pair_comm y (coord (p e))]
    have e₃ := hP.opposite _ _ _ _ _ (hmove hQd) (hmove hQd') hne
    tauto
  set sd : ℤ := if P (coord (p a)) (coord (p b)) (coord (p d)) y then 1 else -1 with hsd
  have hsd' : (if P (coord (p a)) (coord (p b)) (coord (p d')) y then (1 : ℤ) else -1) = -sd := by
    rw [hsd]
    split_ifs <;> tauto
  rw [hsd'] at hmq'
  -- the chain at the edge `(a, b)` of the link has the two triangles `d` and `d'` only
  have hz : (∑ t, if Function.Injective (τ t) then
        linkCoefficient (coord ∘ p) v (coord (p a)) (coord (p b)) (τ t) else 0) =
      w (coord (p a)) (coord (p b)) (coord (p d)) +
        w (coord (p a)) (coord (p b)) (coord (p d')) := by
    rw [hw, ← Finset.sum_pair (f := fun c ↦ w (coord (p a)) (coord (p b)) c) hne]
    refine (Finset.sum_subset (fun x hx ↦ ?_) fun x _ hx ↦ ?_).symm
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact TriangleSurface.mem_vertices.2 ⟨_, hLd, by simp⟩
      · rw [Finset.mem_singleton.1 hx]
        exact TriangleSurface.mem_vertices.2 ⟨_, hLd', by simp⟩
    · by_contra hwx
      exact hx (by simpa using eq_or_eq_of_edge_subset hLs hLd hLd' hne (hwT _ _ _ hwx))
  have hterm := fun t ↦ h.sign_eq_mul_linkCoefficient hP (hτ t) (hu ▸ hul) hab hva hvb hq' hd'
    hqd'
  simp only [← hy, hsd'] at hterm
  rw [hu, Finset.sum_congr rfl fun t _ ↦ hterm t, ← Finset.mul_sum, hz, hmq, hmq']
  ring

end IsCoveredPolyhedron

end Canon.SphereTheorem
