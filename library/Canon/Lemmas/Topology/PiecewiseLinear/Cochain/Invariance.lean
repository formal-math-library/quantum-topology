/-
Simplicial approximations of homeomorphisms induce bijections on cohomology.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.Approximation
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.SplitEdge
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Invariance of simplicial cohomology

Subdividing edges makes faces small and keeps the classes, so an approximation of a homeomorphism
of pairs of finite polyhedra has a right and a left inverse on classes.

## Main results

* `SimplicialCochain.exists_small_subdivision`: small faces by subdividing edges.
* `SimplicialCochain.bijective_map_of_isApproximation`: invariance.
-/

noncomputable section

open Finset Geometry Geometry.SimplicialComplex HandleCalculus

namespace SimplicialCochain

/-- The polyhedron of a finite complex is compact. -/
theorem isCompact_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) : IsCompact K.space :=
  hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ

/-- A finite complex has finitely many vertices. -/
theorem finite_vertices {E : Type*} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) : K.vertices.Finite :=
  (hK.biUnion fun c _ => c.finite_toSet).subset fun v hv =>
    Set.mem_biUnion hv (mem_coe.2 (mem_singleton_self v))

/-- Approximations of a map of pairs are maps of pairs. -/
theorem IsApproximation.isPairMap {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] [DecidableEq F] {K L : SimplicialComplex ℝ E} {K' L' : SimplicialComplex ℝ F}
    {h f : E → F} (hf : IsApproximation K K' h f) (hsub : L.faces ⊆ K.faces)
    (hsub' : L'.faces ⊆ K'.faces) (hL : Set.MapsTo h L.space L'.space) :
    IsPairMap K L K' L' f :=
  ⟨fun _ ha => hf.image_mem_faces ha, fun _ ha => (hf.restrict hsub hsub' hL).image_mem_faces ha⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- Subdividing edges makes the faces of a finite complex small and keeps every property that
survives it. -/
theorem exists_small_subdivision (Q : SimplicialComplex ℝ E → Prop)
    (hQ : ∀ K, Q K → ∀ (a b : E) (θ : ℝ) (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1),
      Q (K.splitEdge hab h0 h1))
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) (hQK : Q K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K' : SimplicialComplex ℝ E, Q K' ∧ K'.faces.Finite ∧ K'.space = K.space ∧
      (∀ σ ∈ K'.faces, ∃ s ∈ K.faces, convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E)) ∧
      ∀ σ ∈ K'.faces, ∀ u ∈ σ, ∀ v ∈ σ, dist u v < δ := by
  classical
  have hV : K.vertices.Finite := finite_vertices hK
  set V := Submodule.span ℝ K.vertices
  have : FiniteDimensional ℝ V := .span_of_finite ℝ hV
  let B := Module.finBasis ℝ V
  choose c hc using fun i => (B.coord i).exists_extend
  have hspan : ∀ x ∈ K.space, x ∈ V := fun x hx => by
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact (convexHull_min (fun v hv => Submodule.subset_span (show v ∈ K.vertices from
      K.down_closed hs (singleton_subset_iff.2 hv) (singleton_nonempty v))) V.convex) hxs
  set C : ℝ := ∑ i, ‖(B i : E)‖ + 1
  have hC : 0 < C := by positivity
  set η : ℝ := δ / (2 * C)
  have hη : 0 < η := by positivity
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ v ∈ K.vertices, ∀ i, |c i v| ≤ R * η := by
    obtain ⟨R, hR⟩ := exists_nat_gt (∑ v ∈ hV.toFinset, ∑ i, |c i v| / η)
    refine ⟨R, fun v hv i => ?_⟩
    have : |c i v| / η ≤ R := le_trans
      (le_trans (single_le_sum (f := fun i => |c i v| / η) (fun _ _ => by positivity) (mem_univ i))
        (single_le_sum (f := fun v => ∑ i, |c i v| / η) (fun _ _ => by positivity)
          (hV.mem_toFinset.2 hv))) hR.le
    rwa [div_le_iff₀ hη] at this
  let ℓ : Fin (Module.finrank ℝ V) × ℤ → (E →ᵃ[ℝ] ℝ) := fun p =>
    (c p.1).toAffineMap - AffineMap.const ℝ E (p.2 * η)
  obtain ⟨K', hQ', hK', hsp, href, hsign⟩ := exists_sign_subdivision_of_invariant Q hQ K hK hQK
    (L := ℓ '' (Set.univ ×ˢ Set.Icc (-(R : ℤ)) R))
    ((Set.finite_univ.prod (Set.finite_Icc _ _)).image ℓ)
  refine ⟨K', hQ', hK', hsp, href, fun σ hσ u hu v hv => ?_⟩
  have hrange : ∀ x ∈ K.space, ∀ i, |c i x| ≤ R * η := fun x hx i => by
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    rw [abs_le]
    exact ((convex_Icc _ _).linear_preimage (c i)).convexHull_subset_iff.2 (fun w hw =>
      show c i w ∈ Set.Icc (-(R * η)) (R * η) from abs_le.1 (hR w (K.down_closed hs
        (singleton_subset_iff.2 hw) (singleton_nonempty w)) i)) hxs
  have hsep : ∀ (i) (x y : E), x ∈ σ → y ∈ σ → c i x - c i y ≤ η := fun i x y hx hy => by
    have hxK : ∀ z ∈ σ, z ∈ K.space := fun z hz =>
      hsp ▸ K'.convexHull_subset_space hσ (subset_convexHull ℝ _ hz)
    by_contra h
    push Not at h
    have h1 := Int.lt_floor_add_one (c i y / η)
    have h2 := Int.floor_le (c i y / η)
    rw [le_div_iff₀ hη] at h2
    rw [div_lt_iff₀ hη] at h1
    have hby := abs_le.1 (hrange y (hxK y hy) i)
    have hbx := abs_le.1 (hrange x (hxK x hx) i)
    have hk : ⌊c i y / η⌋ + 1 ∈ Set.Icc (-(R : ℤ)) R := by
      constructor
      · have : (-(R : ℝ)) * η < ((⌊c i y / η⌋ + 1 : ℤ) : ℝ) * η := by push_cast; linarith
        exact_mod_cast (lt_of_mul_lt_mul_right this hη.le).le
      · have : ((⌊c i y / η⌋ + 1 : ℤ) : ℝ) * η < R * η := by push_cast; linarith
        exact_mod_cast (lt_of_mul_lt_mul_right this hη.le).le
    rcases hsign σ hσ (ℓ (i, ⌊c i y / η⌋ + 1)) (Set.mem_image_of_mem _ ⟨Set.mem_univ _, hk⟩)
      with hs | hs
    · have := hs y (subset_convexHull ℝ _ hy)
      simp [ℓ] at this
      linarith
    · have := hs x (subset_convexHull ℝ _ hx)
      simp [ℓ] at this
      linarith
  have hdV : u - v ∈ V := V.sub_mem
    (hspan u (hsp ▸ K'.convexHull_subset_space hσ (subset_convexHull ℝ _ hu)))
    (hspan v (hsp ▸ K'.convexHull_subset_space hσ (subset_convexHull ℝ _ hv)))
  have hrepr : u - v = ∑ i, c i (u - v) • (B i : E) := by
    conv_lhs => rw [show u - v = ((⟨_, hdV⟩ : V) : E) from rfl, ← B.sum_repr ⟨_, hdV⟩]
    rw [Submodule.coe_sum]
    exact sum_congr rfl fun i _ => by
      rw [Submodule.coe_smul, ← B.coord_apply, ← hc i]
      rfl
  rw [dist_eq_norm, hrepr]
  calc ‖∑ i, c i (u - v) • (B i : E)‖ ≤ ∑ i, η * ‖(B i : E)‖ :=
        norm_sum_le_of_le _ fun i _ => by
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
          rw [map_sub, abs_le]
          exact ⟨by linarith [hsep i v u hv hu], hsep i u v hu hv⟩
    _ = η * (C - 1) := by rw [← mul_sum]; simp [C]
    _ < δ := by
        have : η * C = δ / 2 := by simp only [η]; field_simp
        nlinarith

variable {K L : SimplicialComplex ℝ E} {n : ℕ}

variable (K L n) in
/-- The properties kept while subdividing the edges of a pair. -/
def IsClassSubdivision (K' : SimplicialComplex ℝ E) : Prop :=
  ∃ (L' : SimplicialComplex ℝ E) (w : E → E) (hw : IsPairMap K' L' K L w),
    L'.faces ⊆ K'.faces ∧ L'.space = L.space ∧ IsApproximation K' K id w ∧
      Function.Bijective (hw.map n)

theorem isClassSubdivision_self (hsub : L.faces ⊆ K.faces) : IsClassSubdivision K L n K := by
  obtain ⟨h, e⟩ := IsPairMap.id_map K L (n := n)
  exact ⟨L, id, h, hsub, rfl, .refl K, by rw [e]; exact Function.bijective_id⟩

omit [NormedSpace ℝ E] in
theorem splitEdge_eq_self [Module ℝ E] {M : SimplicialComplex ℝ E} {a b : E} {θ : ℝ} (hab : a ≠ b)
    (h0 : 0 < θ) (h1 : θ < 1) (h : ({a, b} : Finset E) ∉ M.faces) :
    M.splitEdge hab h0 h1 = M := by
  have hno : ∀ {s : Finset E}, s ∈ M.faces → ¬{a, b} ⊆ s := fun hs hsub' =>
    h (M.down_closed hs hsub' (insert_nonempty _ _))
  refine SimplicialComplex.ext (Set.ext fun s => (mem_faces_splitEdge_iff hab h0 h1).trans
    ⟨?_, fun hs => Or.inl ⟨hs, hno hs⟩⟩)
  rintro (⟨hs, -⟩ | ⟨t, -, ht, -⟩)
  · exact hs
  · exact absurd subset_union_right (hno ht)

/-- Subdividing an edge keeps the classes. -/
theorem IsClassSubdivision.splitEdge {K' : SimplicialComplex ℝ E}
    (h : IsClassSubdivision K L n K') (a b : E) (θ : ℝ) (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1) :
    IsClassSubdivision K L n (K'.splitEdge hab h0 h1) := by
  by_cases he : ({a, b} : Finset E) ∈ K'.faces
  swap
  · rwa [splitEdge_eq_self hab h0 h1 he]
  obtain ⟨L', w, hw, hsub, hsp, happ, hbij⟩ := h
  have hp : AffineMap.lineMap a b θ ∉ K'.vertices := fun h =>
    lineMap_notMem_of_edge_mem hab h0 h1 he h (mem_singleton_self _)
  have hpm := isPairMap_splitEdge (hab := hab) (h0 := h0) (h1 := h1) hsub hp
  refine ⟨L'.splitEdge hab h0 h1, _, hw.comp hpm, fun s hs => ?_,
    (space_splitEdge hab h0 h1).trans hsp, happ.comp (isApproximation_of_refines (fun s hs =>
      exists_convexHull_subset_of_mem_faces_splitEdge hab h0 h1 hs) fun v hv d hd hvd => ?_), ?_⟩
  · rw [mem_faces_splitEdge_iff hab h0 h1] at hs ⊢
    exact hs.imp (fun h => ⟨hsub h.1, h.2⟩) fun ⟨t, h, h', e⟩ => ⟨t, h, hsub h', e⟩
  · rcases eq_or_ne v (AffineMap.lineMap a b θ) with rfl | hne
    · rw [Function.update_self]
      refine (IsInnerPoint.subset (x := AffineMap.lineMap a b θ)
        ⟨fun z => if z = a then 1 - θ else θ, fun z hz => ?_, ?_, ?_⟩ he hd hvd) (by simp)
      · dsimp only
        split_ifs <;> linarith
      · simp [sum_pair hab, hab.symm]
      · simp [sum_pair hab, hab.symm, AffineMap.lineMap_apply_module]
    · rw [Function.update_of_ne hne, id]
      have hvK : ({v} : Finset E) ∈ K'.faces := by
        rcases (mem_faces_splitEdge_iff hab h0 h1).1 hv with ⟨h, -⟩ | ⟨t, -, ht, et⟩
        · exact h
        · exact absurd (et.ge (mem_insert_self _ _)) (by simpa using hne.symm)
      exact singleton_subset_iff.1 (IsInnerPoint.subset (x := v)
        ⟨fun _ => 1, by simp, by simp, by simp⟩ hvK hd hvd)
  · rw [IsPairMap.map_comp hw hpm]
    exact (bijective_map_splitEdge hsub hp).comp hbij

/-- **Invariance.** An approximation of a homeomorphism of pairs of finite polyhedra induces a
bijection on cohomology. -/
theorem bijective_map_of_isApproximation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [DecidableEq F] {K' L' : SimplicialComplex ℝ F} (hK : K.faces.Finite) (hK' : K'.faces.Finite)
    (hsub : L.faces ⊆ K.faces) (hsub' : L'.faces ⊆ K'.faces) {h : E → F} {h' : F → E}
    (hc : ContinuousOn h K.space) (hc' : ContinuousOn h' K'.space)
    (hh : Set.MapsTo h K.space K'.space) (hh' : Set.MapsTo h' K'.space K.space)
    (hinv : Set.LeftInvOn h' h K.space) (hinv' : Set.LeftInvOn h h' K'.space)
    (hL : Set.MapsTo h L.space L'.space) (hL' : Set.MapsTo h' L'.space L.space)
    {f : E → F} (hf : IsApproximation K K' h f) :
    Function.Bijective ((hf.isPairMap hsub hsub' hL).map n) := by
  classical
  obtain ⟨δ, hδ, hq⟩ := exists_isApproximation hK (isCompact_space hK') hc' hh'
  obtain ⟨K₂, ⟨L₂, w, hw, hsub₂, hsp₂L, hwa, hwbij⟩, hK₂, hsp₂, -, hsmall⟩ :=
    exists_small_subdivision (IsClassSubdivision K' L' n)
      (fun _ h a b θ hab h0 h1 => h.splitEdge a b θ hab h0 h1) hK'
      (isClassSubdivision_self hsub') hδ
  obtain ⟨q, hqa⟩ := hq K₂ hsp₂.le hsmall
  have hqL : Set.MapsTo h' L₂.space L.space := hsp₂L ▸ hL'
  have hqp := hqa.isPairMap hsub₂ hsub hqL
  obtain ⟨δ', hδ', hr⟩ := exists_isApproximation hK₂ (isCompact_space hK) hc
    (show Set.MapsTo h K.space K₂.space from hsp₂.symm ▸ hh)
  obtain ⟨K₃, ⟨L₃, w', hw', hsub₃, hsp₃L, hwa', hwbij'⟩, hK₃, hsp₃, -, hsmall'⟩ :=
    exists_small_subdivision (IsClassSubdivision K L n)
      (fun _ h a b θ hab h0 h1 => h.splitEdge a b θ hab h0 h1) hK
      (isClassSubdivision_self hsub) hδ'
  obtain ⟨r, hra⟩ := hr K₃ hsp₃.le hsmall'
  have hrL : Set.MapsTo h L₃.space L₂.space := by rw [hsp₃L, hsp₂L]; exact hL
  have hrp := hra.isPairMap hsub₃ hsub₂ hrL
  set fM := (hf.isPairMap hsub hsub' hL).map n with hfM
  -- the composite on `K'` and that on `K` approximate the identity
  have h1 : IsApproximation K₂ K' id (f ∘ q) :=
    (hf.comp hqa).congr fun x hx => hinv' (hsp₂ ▸ hx)
  have h2 : IsApproximation K₃ K id (q ∘ r) :=
    (hqa.comp hra).congr fun x hx => hinv (hsp₃ ▸ hx)
  have e1 : ((hf.isPairMap hsub hsub' hL).comp hqp).map n = hw.map n :=
    IsPairMap.map_eq_of_contiguous (finite_vertices hK₂) _ hw
      (fun a ha => h1.image_union_mem_faces hwa ha) fun a ha =>
      (h1.restrict hsub₂ hsub' (hsp₂L ▸ Set.mapsTo_id _)).image_union_mem_faces
        (hwa.restrict hsub₂ hsub' (hsp₂L ▸ Set.mapsTo_id _)) ha
  have e2 : (hqp.comp hrp).map n = hw'.map n :=
    IsPairMap.map_eq_of_contiguous (finite_vertices hK₃) _ hw'
      (fun a ha => h2.image_union_mem_faces hwa' ha) fun a ha =>
      (h2.restrict hsub₃ hsub (hsp₃L ▸ Set.mapsTo_id _)).image_union_mem_faces
        (hwa'.restrict hsub₃ hsub (hsp₃L ▸ Set.mapsTo_id _)) ha
  rw [IsPairMap.map_comp (hf.isPairMap hsub hsub' hL) hqp] at e1
  rw [IsPairMap.map_comp hqp hrp] at e2
  rw [← e1] at hwbij
  rw [← e2] at hwbij'
  have hqinj : Function.Injective (hqp.map n) := by
    intro x y e
    exact hwbij'.1 (congrArg (hrp.map n) e)
  have hqbij : Function.Bijective (hqp.map n) :=
    ⟨hqinj, fun y => by
      obtain ⟨x, hx⟩ := hwbij.2 y
      exact ⟨fM x, hx⟩⟩
  exact (Function.Bijective.of_comp_iff' hqbij _).1 hwbij

end SimplicialCochain
