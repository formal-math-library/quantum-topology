/-
Pieces of the ideals of one colength on which the pair of the ideal is constant.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Intertwiner
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.IdealSets
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.FinitePairs
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Orbit.ResidualCharpoly
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.SubspaceSets

/-!
# Orbit pieces of the ideals

The pairs of `y` and the top coefficient on the ideals modulo their multiples of `x` have one
characteristic polynomial, so finitely many classes occur.  Hence the ideals of one colength
split into finitely many constructible pieces, on each of which a fixed pair and a frame that is
rational in the coordinates of the ideal describe this quotient.

## Main definitions

* `SkeinStructure.PlaneCurve.IdealFrame`: a frame of an ideal modulo `x` for a fixed pair.

## Main results

* `SkeinStructure.PlaneCurve.exists_orbitPieces`: the pieces.
* `SkeinStructure.PlaneCurve.IdealFrame.idealValue_eq`: the value on a piece.
-/

open Set Module Polynomial Matrix
open SkeinStructure.Constructible
open scoped ComplexOrder

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- The matrices `g` and `φ` present `W / x W` with `y` and the top coefficient as the pair
`(a, η)`: `g` takes values in `W`, `φ` is left inverse to it, has the kernel `x W` on `W` and
carries the operator and the covector. -/
structure IdealFrame (f : Polynomial (PowerSeries ℂ)) (l : ℕ)
    (W : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ))
    (g : Matrix (Fin (l + 1) × Fin f.natDegree) (Fin f.natDegree) ℂ)
    (φ : Matrix (Fin f.natDegree) (Fin (l + 1) × Fin f.natDegree) ℂ)
    (a : End ℂ (Fin f.natDegree → ℂ)) (η : Dual ℂ (Fin f.natDegree → ℂ)) : Prop where
  mem : ∀ z, g *ᵥ z ∈ W
  leftInverse : φ * g = 1
  map_eq_zero_iff : ∀ v ∈ W, φ *ᵥ v = 0 ↔ v ∈ W.map (mulX (l + 1) f.natDegree)
  map_mulY : ∀ v ∈ W, φ *ᵥ mulY f (l + 1) f.natDegree v = a (φ *ᵥ v)
  map_topCoeff : ∀ v ∈ W, η (φ *ᵥ v) = topCoeff (l + 1) f.natDegree v

variable {f : Polynomial (PowerSeries ℂ)} {l : ℕ}

/-- A covector composed with a matrix. -/
theorem single_vecMul_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (η : Dual ℂ (m → ℂ)) (G : Matrix m n ℂ) (i : n) :
    ((fun j => η (Pi.single j 1)) ᵥ* G) i = η (G *ᵥ Pi.single i 1) := by
  rw [← (Pi.basisFun ℂ m).sum_repr (G *ᵥ Pi.single i 1), map_sum]
  simp [Matrix.vecMul, dotProduct, Matrix.mulVec_single, mul_comm]

/-- A matrix with an invertible square submatrix of all its rows has an invertible Gram matrix. -/
theorem det_mul_conjTranspose_ne_zero {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (G : Matrix m n ℂ) (c : m → n) (hc : (G.submatrix id c).det ≠ 0) : (G * Gᴴ).det ≠ 0 := by
  intro h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine hv0 (Matrix.eq_zero_of_mulVec_eq_zero (M := (G.submatrix id c)ᴴ) ?_ ?_)
  · rw [Matrix.det_conjTranspose]
    exact star_ne_zero.2 hc
  · funext i
    exact congrFun ((Matrix.self_mul_conjTranspose_mulVec_eq_zero G v).1 hv) (c i)

/-- An intertwiner and its normalised adjoint frame the ideal. -/
theorem idealFrame_of_isIntertwiner (hf : f.Monic)
    {W : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)} (hW : W ∈ idealSubspaces f l)
    {a : End ℂ (Fin f.natDegree → ℂ)} {η : Dual ℂ (Fin f.natDegree → ℂ)}
    {G : Matrix (Fin f.natDegree) (Fin (l + 1) × Fin f.natDegree) ℂ}
    (h : IsIntertwiner (toMatrix (subspaceCoord W))
      (LinearMap.toMatrix' (mulX (l + 1) f.natDegree))
      (LinearMap.toMatrix' (mulY f (l + 1) f.natDegree))
      (fun i => topCoeff (l + 1) f.natDegree (Pi.single i 1)) (LinearMap.toMatrix' a)
      (fun i => η (Pi.single i 1)) G) :
    IdealFrame f l W (Gᴴ * (G * Gᴴ)⁻¹) G a η := by
  classical
  obtain ⟨hP, hT, hS, hη, c, hc⟩ := h
  set P := toMatrix (subspaceCoord W)
  have hfix : ∀ v ∈ W, P *ᵥ v = v := fun v => (toMatrix_subspaceCoord_mulVec_eq_self_iff W v).2
  have hleft : G * (Gᴴ * (G * Gᴴ)⁻¹) = 1 := by
    rw [← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_mul_conjTranspose_ne_zero G c hc))
  have hmem : ∀ z, (Gᴴ * (G * Gᴴ)⁻¹) *ᵥ z ∈ W := fun z => by
    have e : Gᴴ = P * Gᴴ := by
      conv_lhs => rw [← hP, conjTranspose_mul, conjTranspose_toMatrix_subspaceCoord]
    rw [e, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    exact toMatrix_subspaceCoord_mulVec_mem W _
  have hkill : ∀ v ∈ W.map (mulX (l + 1) f.natDegree), G *ᵥ v = 0 := by
    rintro _ ⟨w, hw, rfl⟩
    conv_lhs => rw [← hfix w hw, ← LinearMap.toMatrix'_mulVec]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hT, Matrix.zero_mulVec]
  have hker : W.map (mulX (l + 1) f.natDegree) = W ⊓ LinearMap.ker G.toLin' := by
    refine Submodule.eq_of_le_of_finrank_le
      (le_inf (Submodule.map_le_iff_le_comap.2 hW.1) fun v hv => hkill v hv) ?_
    have h₁ := (G.toLin'.domRestrict W).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 fun z => ⟨⟨_, hmem z⟩, by
        rw [LinearMap.domRestrict_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hleft,
          Matrix.one_mulVec]⟩,
      finrank_top, finrank_fintype_fun_eq_card, Fintype.card_fin, LinearMap.ker_domRestrict] at h₁
    have h₂ := finrank_map_mulX_add hf hW
    have h₃ := (Submodule.comapSubtypeEquivOfLe
      (inf_le_left : W ⊓ LinearMap.ker G.toLin' ≤ W)).finrank_eq
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq] at h₃
    omega
  refine ⟨hmem, hleft, fun v hv => ⟨fun h => hker.ge ⟨hv, h⟩, hkill v⟩, fun v hv => ?_,
    fun v hv => ?_⟩
  · conv_lhs => rw [← hfix v hv, ← LinearMap.toMatrix'_mulVec]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hS, ← Matrix.mulVec_mulVec,
      LinearMap.toMatrix'_mulVec]
  · have e : ∀ {m : Type} [Fintype m] [DecidableEq m] (θ : Dual ℂ (m → ℂ)) (u : m → ℂ),
        θ u = (fun i => θ (Pi.single i 1)) ⬝ᵥ u := fun θ u => by
      rw [← (Pi.basisFun ℂ _).sum_repr u, map_sum]
      simp [dotProduct, mul_comm, Pi.single_apply]
    rw [e, Matrix.dotProduct_mulVec, hη, ← Matrix.dotProduct_mulVec, hfix v hv, ← e]

/-- Every ideal has an intertwiner to one of the finitely many pairs of its residual polynomial. -/
theorem exists_isIntertwiner (hf : f.Monic)
    {T : Finset (End ℂ (Fin f.natDegree → ℂ) × Dual ℂ (Fin f.natDegree → ℂ))}
    (hT : ∀ a η, LinearMap.charpoly a = f.map PowerSeries.constantCoeff →
      ∃ e : (Fin f.natDegree → ℂ) ≃ₗ[ℂ] Fin f.natDegree → ℂ, ∃ t ∈ T,
        a = e.toLinearMap ∘ₗ t.1 ∘ₗ e.symm.toLinearMap ∧ η = t.2 ∘ₗ e.symm.toLinearMap)
    {W : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)} (hW : W ∈ idealSubspaces f l) :
    ∃ t ∈ T, ∃ G, IsIntertwiner (toMatrix (subspaceCoord W))
      (LinearMap.toMatrix' (mulX (l + 1) f.natDegree))
      (LinearMap.toMatrix' (mulY f (l + 1) f.natDegree))
      (fun i => topCoeff (l + 1) f.natDegree (Pi.single i 1)) (LinearMap.toMatrix' t.1)
      (fun i => t.2 (Pi.single i 1)) G := by
  set P := toMatrix (subspaceCoord W)
  let Q := Submodule.mapQ _ _ ((mulY f (l + 1) f.natDegree).restrict hW.2.1)
    (shifted_le_comap_mulY hf hW.2.1)
  let E : (W ⧸ shifted (l + 1) f.natDegree W) ≃ₗ[ℂ] Fin f.natDegree → ℂ :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [finrank_quotient_shifted hf hW, finrank_fintype_fun_eq_card, Fintype.card_fin])
  let η : Dual ℂ (Fin f.natDegree → ℂ) := ((shifted (l + 1) f.natDegree W).liftQ
    ((topCoeff (l + 1) f.natDegree).comp W.subtype) (shifted_le_ker_topCoeff W)) ∘ₗ
      E.symm.toLinearMap
  obtain ⟨e, t, ht, ha, hη⟩ := hT (E.conj Q) η
    ((LinearEquiv.charpoly_conj E Q).trans (charpoly_mapQ_mulY hf hW))
  let π : (Fin (l + 1) × Fin f.natDegree → ℂ) →ₗ[ℂ] W :=
    P.toLin'.codRestrict W fun v => toMatrix_subspaceCoord_mulVec_mem W v
  let Φ := e.symm.toLinearMap ∘ₗ E.toLinearMap ∘ₗ (shifted (l + 1) f.natDegree W).mkQ ∘ₗ π
  have hπ : ∀ v, (hv : v ∈ W) → π v = ⟨v, hv⟩ := fun v hv =>
    Subtype.ext ((toMatrix_subspaceCoord_mulVec_eq_self_iff W v).2 hv)
  have hG : ∀ v, LinearMap.toMatrix' Φ *ᵥ v = Φ v := LinearMap.toMatrix'_mulVec Φ
  have hP : ∀ v, P *ᵥ v ∈ W := toMatrix_subspaceCoord_mulVec_mem W
  refine ⟨t, ht, LinearMap.toMatrix' Φ, ?_, ?_, ?_, ?_, ?_⟩
  · refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hG]
    simp only [Φ, LinearMap.comp_apply, hπ _ (hP v)]
    rfl
  · refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hG, LinearMap.toMatrix'_mulVec,
      map_zero, LinearMap.zero_apply]
    simp only [Φ, LinearMap.comp_apply, hπ _ (hW.1 (hP v)), Submodule.mkQ_apply]
    rw [(Submodule.Quotient.mk_eq_zero _).2
      (show _ ∈ shifted (l + 1) f.natDegree W from Submodule.mem_map_of_mem (hP v))]
    simp
  · refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hG, LinearMap.toMatrix'_mulVec]
    simp only [Φ, LinearMap.comp_apply, hπ _ (hW.2.1 (hP v))]
    have h := LinearMap.congr_fun ha (E (Submodule.Quotient.mk (π v)))
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] at h
    simp only [LinearEquiv.coe_coe, Submodule.mkQ_apply]
    rw [← e.symm_apply_apply (t.1 _), ← h]
    rfl
  · funext i
    have h := LinearMap.congr_fun hη (E (Submodule.Quotient.mk (π (Pi.single i 1))))
    simp only [η, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h
    rw [single_vecMul_eq, single_vecMul_eq, hG]
    exact h.symm
  · have hsurj : Function.Surjective Φ := by
      refine e.symm.surjective.comp (E.surjective.comp ((Submodule.mkQ_surjective _).comp ?_))
      exact fun w => ⟨w, hπ w w.2⟩
    have hrank : (LinearMap.toMatrix' Φ)ᵀ.rank = f.natDegree := by
      rw [Matrix.rank_transpose, Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix',
        LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_fin]
    obtain ⟨c, hc⟩ := exists_linearIndependent_rows _ hrank.ge
    refine ⟨c, ?_⟩
    rw [← Matrix.det_transpose]
    exact ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_rows_iff_isUnit.1 hc)).ne_zero

/-- **Orbit pieces.** The ideals of colength `l` split into finitely many disjoint constructible
pieces with a fixed pair and a rational frame on each. -/
theorem exists_orbitPieces (f : Polynomial (PowerSeries ℂ)) (hf : f.Monic) (l : ℕ) :
    ∃ (N : ℕ) (P : Fin N → Set (Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)))
      (a : Fin N → End ℂ (Fin f.natDegree → ℂ)) (η : Fin N → Dual ℂ (Fin f.natDegree → ℂ))
      (g : Fin N → ((Fin (l + 1) × Fin f.natDegree) × (Fin (l + 1) × Fin f.natDegree) × Bool → ℝ) →
        Matrix (Fin (l + 1) × Fin f.natDegree) (Fin f.natDegree) ℂ)
      (φ : Fin N → ((Fin (l + 1) × Fin f.natDegree) × (Fin (l + 1) × Fin f.natDegree) × Bool → ℝ) →
        Matrix (Fin f.natDegree) (Fin (l + 1) × Fin f.natDegree) ℂ),
      idealSubspaces f l = ⋃ k, P k ∧ (Pairwise fun k k' => Disjoint (P k) (P k')) ∧
      (∀ k, IsConstructible (subspaceCoord '' P k)) ∧
      (∀ k i j, IsRationalOn (fun x => g k x i j) (subspaceCoord '' P k)) ∧
      (∀ k i j, IsRationalOn (fun x => φ k x i j) (subspaceCoord '' P k)) ∧
      ∀ k, ∀ W ∈ P k,
        IdealFrame f l W (g k (subspaceCoord W)) (φ k (subspaceCoord W)) (a k) (η k) := by
  classical
  obtain ⟨T, hT⟩ := exists_finite_pairs_charpoly (ι := Fin f.natDegree)
    (f.map PowerSeries.constantCoeff)
  set X := subspaceCoord '' idealSubspaces f l with hX
  set Tm := LinearMap.toMatrix' (mulX (l + 1) f.natDegree)
  set Sm := LinearMap.toMatrix' (mulY f (l + 1) f.natDegree)
  set v := fun i => topCoeff (l + 1) f.natDegree (Pi.single i 1)
  let t : Fin T.card → End ℂ (Fin f.natDegree → ℂ) × Dual ℂ (Fin f.natDegree → ℂ) := fun i =>
    (T.equivFin.symm i).1
  have hp := fun i => exists_intertwiner_pieces (isConstructible_idealSubspaces f l)
    (fun x => toMatrix x) (fun _ => Tm) (fun _ => Sm) (fun _ => v) (isRationalOn_toMatrix id X)
    (fun _ _ => IsRationalOn.const _ _) (fun _ _ => IsRationalOn.const _ _)
    (fun _ => IsRationalOn.const _ _) (LinearMap.toMatrix' (t i).1)
    fun j => (t i).2 (Pi.single j 1)
  let K : Fin T.card → Set _ := fun i => {x ∈ X | ∃ G, IsIntertwiner (toMatrix x) Tm Sm v
    (LinearMap.toMatrix' (t i).1) (fun j => (t i).2 (Pi.single j 1)) G}
  choose hK M U G hU hUd hKU hG hGi using hp
  let e := (Fintype.equivFin ((i : Fin T.card) × Fin (M i))).symm
  let V : Fin _ → Set _ := fun k =>
    U (e k).1 (e k).2 \ ⋃ i ∈ Finset.univ.filter (· < (e k).1), K i
  have hUK : ∀ i m, U i m ⊆ K i := fun i m x hx => (hKU i).ge (mem_iUnion.2 ⟨m, hx⟩)
  have hVX : ∀ k, V k ⊆ X := fun k x hx => (hUK _ _ hx.1).1
  have himage : ∀ k, subspaceCoord '' (idealSubspaces f l ∩ subspaceCoord ⁻¹' V k) = V k :=
    fun k => by rw [image_inter_preimage, inter_eq_right.2 (hVX k)]
  let Φ : Fin _ → _ → Matrix (Fin f.natDegree) (Fin (l + 1) × Fin f.natDegree) ℂ := fun k x =>
    G (e k).1 (e k).2 x
  have hdet : ∀ k, ∀ x ∈ V k, (Φ k x * (Φ k x)ᴴ).det ≠ 0 := fun k x hx => by
    obtain ⟨-, -, -, -, c, hc⟩ := hGi _ _ x hx.1
    exact det_mul_conjTranspose_ne_zero (Φ k x) c hc
  refine ⟨_, fun k => idealSubspaces f l ∩ subspaceCoord ⁻¹' V k, fun k => (t (e k).1).1,
    fun k => (t (e k).1).2, fun k x => (Φ k x)ᴴ * (Φ k x * (Φ k x)ᴴ)⁻¹, Φ, ?_, ?_,
    fun k => ?_, fun k i j => ?_, fun k i j => ?_, fun k W hW => ?_⟩
  · refine Subset.antisymm (fun W hW => ?_) (iUnion_subset fun k => inter_subset_left)
    obtain ⟨t₀, ht₀, G₀, hG₀⟩ := exists_isIntertwiner hf hT hW
    have hne : (Finset.univ.filter fun i => subspaceCoord W ∈ K i).Nonempty := by
      refine ⟨T.equivFin ⟨t₀, ht₀⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨W, hW, rfl⟩, G₀, ?_⟩⟩
      simp only [t, Equiv.symm_apply_apply]
      exact hG₀
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ id hne
    obtain ⟨m, hm⟩ := mem_iUnion.1 ((hKU i).le (Finset.mem_filter.1 hi).2)
    refine mem_iUnion.2 ⟨e.symm ⟨i, m⟩, hW, ?_⟩
    simp only [mem_preimage, V]
    rw [Equiv.apply_symm_apply]
    refine ⟨hm, fun h => ?_⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
    exact not_le.2 (Finset.mem_filter.1 hj).2 (hmin j (by simpa using hxj))
  · intro k k' hk
    refine disjoint_left.2 fun W hW hW' => ?_
    obtain ⟨-, h⟩ := hW
    obtain ⟨-, h'⟩ := hW'
    rcases lt_trichotomy (e k).1 (e k').1 with hlt | heq | hlt
    · exact h'.2 (mem_iUnion₂.2 ⟨_, by simpa using hlt, hUK _ _ h.1⟩)
    · refine hk (e.injective ?_)
      replace h := h.1
      replace h' := h'.1
      clear hk
      generalize e k = p at h heq
      generalize e k' = q at h' heq
      obtain ⟨i, m⟩ := p
      obtain ⟨i', m'⟩ := q
      obtain rfl : i = i' := heq
      by_contra hm
      exact disjoint_left.1 (hUd i fun hmm => hm (congrArg _ hmm)) h h'
    · exact h.2 (mem_iUnion₂.2 ⟨_, by simpa using hlt, hUK _ _ h'.1⟩)
  · rw [himage]
    exact (hU _ _).diff (IsConstructible.iUnion_finset _ fun i _ => hK i)
  · rw [himage]
    have hr : ∀ i j, IsRationalOn (fun x => Φ k x i j) (V k) := fun i j =>
      (hG _ _ i j).mono fun x hx => hx.1
    have hc : ∀ i j, IsRationalOn (fun x => (Φ k x)ᴴ i j) (V k) := fun i j => by
      simpa only [conjTranspose_apply, Complex.star_def] using (hr j i).conj
    exact IsRationalOn.matrix_mul hc
      (IsRationalOn.nonsingInv (IsRationalOn.matrix_mul hr hc) (hdet k)) i j
  · rw [himage]
    exact (hG _ _ i j).mono fun x hx => hx.1
  · exact idealFrame_of_isIntertwiner hf hW.1 (hGi (e k).1 (e k).2 _ hW.2.1)

/-- A conjugation-invariant function has one value at a pair in all coordinates. -/
theorem apply_finBasis_eq {A : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ψ : ∀ d : ℕ, End ℂ (Fin d → ℂ) → Dual ℂ (Fin d → ℂ) → A}
    (hψ : ∀ d (e : (Fin d → ℂ) ≃ₗ[ℂ] Fin d → ℂ) a η,
      ψ d (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) (η ∘ₗ e.symm.toLinearMap) = ψ d a η)
    (Q : End ℂ V) (θ : Dual ℂ V) {m : ℕ} (e : V ≃ₗ[ℂ] Fin m → ℂ) :
    ψ (finrank ℂ V) ((Module.finBasis ℂ V).equivFun.toLinearMap ∘ₗ Q ∘ₗ
        (Module.finBasis ℂ V).equivFun.symm.toLinearMap)
        (θ ∘ₗ (Module.finBasis ℂ V).equivFun.symm.toLinearMap) =
      ψ m (e.toLinearMap ∘ₗ Q ∘ₗ e.symm.toLinearMap) (θ ∘ₗ e.symm.toLinearMap) := by
  obtain rfl : m = finrank ℂ V := by
    rw [e.finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_fin]
  set b := (Module.finBasis ℂ V).equivFun
  rw [← hψ _ (e.symm ≪≫ₗ b) (e.toLinearMap ∘ₗ Q ∘ₗ e.symm.toLinearMap)]
  congr 1 <;> ext x <;> simp

/-- A conjugation-invariant function takes on a framed ideal its value at the pair. -/
theorem IdealFrame.idealValue_eq {A : Type*} [Zero A] (hf : f.Monic)
    {W : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)} (hW : W ∈ idealSubspaces f l)
    {g : Matrix (Fin (l + 1) × Fin f.natDegree) (Fin f.natDegree) ℂ}
    {φ : Matrix (Fin f.natDegree) (Fin (l + 1) × Fin f.natDegree) ℂ}
    {a : End ℂ (Fin f.natDegree → ℂ)} {η : Dual ℂ (Fin f.natDegree → ℂ)}
    (h : IdealFrame f l W g φ a η)
    {ψ : ∀ d : ℕ, End ℂ (Fin d → ℂ) → Dual ℂ (Fin d → ℂ) → A}
    (hψ : ∀ d (e : (Fin d → ℂ) ≃ₗ[ℂ] Fin d → ℂ) a η,
      ψ d (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) (η ∘ₗ e.symm.toLinearMap) = ψ d a η) :
    idealValue ψ f (l + 1) W = ψ f.natDegree a η := by
  have hker := shifted_le_ker_topCoeff W
  have hcomap := shifted_le_comap_mulY hf hW.2.1
  rw [idealValue, dif_pos ⟨hW.2.1, hker⟩, dif_pos hcomap]
  have hle : shifted (l + 1) f.natDegree W ≤ LinearMap.ker (φ.toLin'.domRestrict W) :=
    fun w hw => (h.map_eq_zero_iff w w.2).2 hw
  let Φ := (shifted (l + 1) f.natDegree W).liftQ (φ.toLin'.domRestrict W) hle
  have hΦ : Function.Bijective Φ := by
    refine ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ fun w hw => ?_), fun z => ?_⟩
    · exact (h.map_eq_zero_iff w w.2).1 hw
    · exact ⟨Submodule.Quotient.mk ⟨g *ᵥ z, h.mem z⟩, by
        simp [Φ, Matrix.mulVec_mulVec, h.leftInverse]⟩
  let Φ' := LinearEquiv.ofBijective Φ hΦ
  refine (apply_finBasis_eq hψ _ _ Φ').trans ?_
  congr 1
  · refine LinearMap.ext fun z => ?_
    obtain ⟨x, rfl⟩ := Φ'.surjective z
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact h.map_mulY w w.2
  · refine LinearMap.ext fun z => ?_
    obtain ⟨x, rfl⟩ := Φ'.surjective z
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact (h.map_topCoeff w w.2).symm

end SkeinStructure.PlaneCurve

end
