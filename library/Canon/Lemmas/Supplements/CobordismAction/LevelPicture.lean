import Canon.Lemmas.CobordismSingularities.LevelProduct
import Canon.Lemmas.Supplements.CobordismAction.PictureBord
import Canon.Lemmas.Tangle.Higher.PointBoundary

/-!
# Pictures on the products of strata with level sets

On the product of a stratum with a framed level set a map of the level set to space, which may
depend on the label of the stratum, gives a picture to a cell, when its derivative is diagonal in
the framing.

## Main definitions

* `Supplements.scalePath d`: the straight path from a diagonal matrix to the identity.
* `Supplements.levelPicture L H O ψ δ G`: the picture.

## Main results

* `Supplements.isPicture_levelPicture`: it is one.
-/

open Function HigherBord HigherFusion CobordismSingularities
open scoped ContDiff Matrix Topology

noncomputable section

namespace Supplements

variable {l j q c r w : ℕ} {K : Fin 3 → ℕ} {A : Type}

/-- The straight path from the diagonal matrix with the entries `d` to the identity. -/
def scalePath (d : Fin 3 → ℝ) : C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ) where
  toFun t := Matrix.diagonal fun i => (1 - (t : ℝ)) * d i + t
  continuous_toFun := by fun_prop

/-- The paths depend continuously on the diagonal matrix. -/
theorem continuous_scalePath : Continuous scalePath := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ (continuous_matrix fun i k => ?_)
  by_cases h : i = k
  · subst h
    simp only [uncurry, scalePath, ContinuousMap.coe_mk, Matrix.diagonal_apply_eq]
    fun_prop
  · simpa [uncurry, scalePath, Matrix.diagonal_apply_ne _ h] using continuous_const

/-- The path begins with the diagonal matrix. -/
theorem scalePath_zero_mulVec (d v : Fin 3 → ℝ) (i : Fin 3) :
    (scalePath d 0 *ᵥ v) i = d i * v i := by
  simp [scalePath, Matrix.mulVec_diagonal]

/-- The determinants along the path. -/
theorem det_scalePath (d : Fin 3 → ℝ) (t : unitInterval) : (scalePath d t).det =
    ((1 - (t : ℝ)) * d 0 + t) * ((1 - (t : ℝ)) * d 1 + t) * ((1 - (t : ℝ)) * d 2 + t) :=
  Matrix.det_diagonal.trans (Fin.prod_univ_three _)

/-- The picture on the product of the stratum with graph `G` and the zeros of `H` in the
coordinates selected by `L`: it is defined at the zeros in `O`, where it is the map `ψ a` with the
straight path from the diagonal matrix `δ a`, for `a` the label of the stratum. -/
def levelPicture (L : Fin q → ℕ) (H : (Fin q → ℝ) → Fin c → ℝ) (O : Set (Fin q → ℝ))
    (ψ δ : A → (Fin q → ℝ) → Fin 3 → ℝ) (G : Set (StratumGraph 3 j A l)) : Set (PicturePoint l) :=
  {z | ∃ zS ∈ G, ∃ s ∈ O, H s = 0 ∧ z.1 = (zS.1.1.1 + extend L s 0, zS.1.1.2) ∧
    z.2 = (ψ zS.2.proj.ofTopology s, scalePath (δ zS.2.proj.ofTopology s))}

variable {G : Set (StratumGraph 3 j A l)} {L : Fin q → ℕ} {H : (Fin q → ℝ) → Fin c → ℝ}
  {Φ : (Fin q → ℝ) → (Fin q → ℝ) × EuclideanSpace ℝ (Fin (3 - j)) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 3)}
  {O U : Set (Fin q → ℝ)} {ψ δ : A → (Fin q → ℝ) → Fin 3 → ℝ}

/-- The points and vectors of a stratum vanish in the coordinates that its double does not use. -/
theorem selected_apply_eq_zero (σ : PBordSimplex r (3 - j) 3 K l) (hG : IsFramedGraph σ w G)
    (hσ : ∀ x ∈ σ.M, ∀ p, extendZero r x.1 (L p) = 0) {zS : StratumGraph 3 j A l} (hz : zS ∈ G)
    (p : Fin q) : zS.1.1.1 (L p) = 0 ∧ zS.1.2.1 (L p) = 0 := by
  obtain ⟨F, -, -, rfl⟩ := hG
  obtain ⟨y, rfl⟩ := hz
  exact ⟨hσ _ y.2.1.1 p,
    extendZero_apply_eq_zero_of_mem_verticalSpace σ (fun y hy => hσ y hy p) y.2.1.1 y.2.1.2⟩

/-- The coordinates selected by `L` of a point of the product are the point of the level set. -/
theorem add_extend_apply_eq (σ : PBordSimplex r (3 - j) 3 K l) (hG : IsFramedGraph σ w G)
    (hL : Injective L) (hσ : ∀ x ∈ σ.M, ∀ p, extendZero r x.1 (L p) = 0)
    {zS : StratumGraph 3 j A l} (hz : zS ∈ G) (s : Fin q → ℝ) :
    (fun i => (zS.1.1.1 + extend L s 0 : ℕ → ℝ) (L i)) = s :=
  funext fun i => by simp [(selected_apply_eq_zero σ hG hσ hz i).1, hL.extend_apply]

/-- The label of a stratum is locally constant, also on the product with a level set. -/
theorem eventually_proj_eq (σ : PBordSimplex r (3 - j) 3 K l) (hG : IsFramedGraph σ w G)
    (hσ : ∀ x ∈ σ.M, ∀ p, extendZero r x.1 (L p) = 0)
    {zS : StratumGraph 3 j A l} (hz : zS ∈ G) (s : Fin q → ℝ) :
    ∀ᶠ x in 𝓝 ((zS.1.1.1 + extend L s 0, zS.1.1.2) : TotalInf 3 l), ∀ zS' ∈ G, ∀ s',
      x = (zS'.1.1.1 + extend L s' 0, zS'.1.1.2) → zS'.2.proj = zS.2.proj := by
  classical
  obtain ⟨F, hF, hlin, rfl⟩ := hG
  -- the part of a point in the stratum
  let R : TotalInf 3 l → Total r 3 l := fun x =>
    (fun i => if (i : ℕ) ∈ Set.range L then 0 else x.1 i, x.2)
  have hR : Continuous R := by
    refine (continuous_pi fun i => ?_).prodMk continuous_snd
    split_ifs
    · exact continuous_const
    · exact (continuous_apply _).comp continuous_fst
  have hRx : ∀ y ∈ σ.M, ∀ s', R (extendZero r y.1 + extend L s' 0, y.2) = y := by
    intro y hy s'
    refine Prod.ext (funext fun i => ?_) rfl
    by_cases h : (i : ℕ) ∈ Set.range L
    · have h0 : extendZero r y.1 i = 0 := by
        obtain ⟨p, hp⟩ := h
        exact hp ▸ hσ y hy p
      simpa [R, h, extendZero] using h0.symm
    · simp [R, h, extendZero, extend_apply' _ _ _ h]
  -- the label at a point
  have hproj : ∀ p p' : cornerBundle σ.M w, p.1.1 = p'.1.1 → (F p).proj = (F p').proj := by
    intro p p' h
    obtain ⟨b, e, he⟩ := hlin p.1.1 p.2.1.1 p.2.2
    rw [he p rfl, he p' h.symm]
  let a : {y : Total r 3 l | y ∈ σ.M ∧ ∀ p : Fin r, (p : ℕ) < w → 0 ≤ y.1 p} →
      WithDiscreteTopology A := fun y =>
    (F ⟨(y.1, 0), ⟨⟨y.2.1, Submodule.zero_mem _⟩, y.2.2⟩⟩).proj
  have ha : Continuous a :=
    (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin (3 - j)))
      (Bundle.Trivial (WithDiscreteTopology A) (EuclideanSpace ℝ (Fin (3 - j))))).comp
      (hF.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk _))
  have haF : ∀ p : cornerBundle σ.M w, (F p).proj = a ⟨p.1.1, p.2.1.1, p.2.2⟩ :=
    fun p => hproj p _ rfl
  obtain ⟨p, rfl⟩ := hz
  obtain ⟨W, hW, hWa⟩ := isOpen_induced_iff.1
    ((isOpen_discrete {a ⟨p.1.1, p.2.1.1, p.2.2⟩}).preimage ha)
  have hmem : ∀ y hy, y ∈ W → a ⟨y, hy⟩ = a ⟨p.1.1, p.2.1.1, p.2.2⟩ := fun y hy h =>
    (Set.ext_iff.1 hWa ⟨y, hy⟩).1 h
  have hpW : p.1.1 ∈ W := (Set.ext_iff.1 hWa ⟨p.1.1, p.2.1.1, p.2.2⟩).2 rfl
  filter_upwards [(hW.preimage hR).mem_nhds
    (show R _ ∈ W from (hRx p.1.1 p.2.1.1 s).symm ▸ hpW)] with x hx zS' hzS' s' hs'
  obtain ⟨p', rfl⟩ := hzS'
  subst hs'
  have h := hmem p'.1.1 ⟨p'.2.1.1, p'.2.2⟩ (hRx p'.1.1 p'.2.1.1 s' ▸ hx)
  exact (haF p').trans (h.trans (haF p).symm)

/-- A vector that is tangent to the level set is a vector of the product over each point of the
stratum. -/
theorem exists_frameValue_eq (σ : PBordSimplex r (3 - j) 3 K l) (hG : IsFramedGraph σ w G)
    (hL : Injective L) (hσ : ∀ x ∈ σ.M, ∀ p, extendZero r x.1 (L p) = 0)
    {zS : StratumGraph 3 j A l} (hz : zS ∈ G) {s u : Fin q → ℝ} (hsU : s ∈ U) (hH : H s = 0)
    (hu : fderiv ℝ H s u = 0) :
    ∃ w ∈ {z : FramedGraph l | z ∈ levelProduct L H Φ G ∧ (fun i => z.1.1.1 (L i)) ∈ U},
      w.1.1 = (zS.1.1.1 + extend L s 0, zS.1.1.2) ∧ w.1.2.2 2 = 0 ∧
        frameValue w = Φ s (u, 0) := by
  have hs := add_extend_apply_eq σ hG hL hσ hz s
  have hz' := hz
  obtain ⟨F, hF, hlin, hGF⟩ := hG
  rw [hGF] at hz'
  obtain ⟨p, hp⟩ := hz'
  obtain ⟨b, e, he⟩ := hlin p.1.1 p.2.1.1 p.2.2
  have h0 : (p.1.1, (0 : (Fin r → ℝ) × (Fin 3 → ℝ))) ∈ cornerBundle σ.M w :=
    ⟨⟨p.2.1.1, Submodule.zero_mem _⟩, p.2.2⟩
  refine ⟨(((zS.1.1.1 + extend L s 0, zS.1.1.2), (extendZero r 0 + extend L u 0, 0)),
    ⟨PUnit.unit, Φ s (u, 0)⟩), ⟨⟨((p.1.1.toInf, (extendZero r 0, 0)), F ⟨_, h0⟩), ?_, s, u, hH,
    hu, ?_, rfl, ?_⟩, ?_⟩, rfl, rfl, rfl⟩
  · rw [hGF]
    exact ⟨⟨_, h0⟩, rfl⟩
  · rw [← hp]
  · have h1 : (F ⟨_, h0⟩).snd = 0 := by
      rw [he ⟨_, h0⟩ rfl]
      exact map_zero e
    rw [h1]
  · show (fun i => (zS.1.1.1 + extend L s 0 : ℕ → ℝ) (L i)) ∈ U
    rwa [hs]

/-- The picture is smooth where the derivative of `ψ a` on the tangent vectors of the product is the
diagonal matrix `δ a`. -/
theorem isSmoothPictureAt_levelPicture (σ : PBordSimplex r (3 - j) 3 K l)
    (hG : IsFramedGraph σ w G) (hL : Injective L)
    (hσ : ∀ x ∈ σ.M, ∀ p, extendZero r x.1 (L p) = 0) (hO : IsOpen O)
    (hψ : ∀ a, ContDiff ℝ ∞ (ψ a)) (hδ : ∀ a, Continuous (δ a))
    (hd : ∀ a, ∀ s ∈ O, H s = 0 → ∀ u, fderiv ℝ H s u = 0 → ∀ v i,
      fderiv ℝ (ψ a) s u i = δ a s i * Φ s (u, v) i)
    {z : PicturePoint l} (hz : z ∈ levelPicture L H O ψ δ G) :
    IsSmoothPictureAt {z | z ∈ levelProduct L H Φ G ∧ (fun i => z.1.1.1 (L i)) ∈ U}
      (levelPicture L H O ψ δ G) z := by
  have hs : ∀ zS ∈ G, ∀ s, (fun i => (zS.1.1.1 + extend L s 0 : ℕ → ℝ) (L i)) = s :=
    fun zS hz s => add_extend_apply_eq σ hG hL hσ hz s
  have hsc : Continuous fun x : TotalInf 3 l => fun i => x.1 (L i) :=
    continuous_pi fun i => (continuous_apply (L i)).comp continuous_fst
  obtain ⟨x, u⟩ := z
  obtain ⟨zS, hz, s, hsO, hH, hx, rfl⟩ := hz
  obtain rfl : x = _ := hx
  set a := zS.2.proj.ofTopology
  have hr : ∀ i, L i < Finset.univ.sup L + 1 := fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
  let P : Ambient (Finset.univ.sup L + 1) 3 l →L[ℝ] Fin q → ℝ :=
    ContinuousLinearMap.pi fun i =>
      (ContinuousLinearMap.proj ⟨L i, hr i⟩).comp (ContinuousLinearMap.fst ℝ _ _)
  refine ⟨_, fun e => ψ a (P e), fun x => scalePath (δ a fun i => x.1 (L i)),
    .of_forall fun e => ((hψ a).comp P.contDiff).contDiffAt,
    (continuous_scalePath.comp ((hδ a).comp hsc)).continuousAt, ?_, ?_⟩
  · filter_upwards [eventually_proj_eq σ hG hσ hz s, (hO.preimage hsc).mem_nhds
      (show (fun i => (zS.1.1.1 + extend L s 0 : ℕ → ℝ) (L i)) ∈ O by rwa [hs zS hz s])]
      with x h1 h2 hx u
    constructor
    · rintro ⟨zS', hz', s', -, -, rfl, hu⟩
      have h3 : (fun i => (zS'.1.1.1 + extend L s' 0 : ℕ → ℝ) (L i)) = s' := hs zS' hz' s'
      rw [h1 zS' hz' s' rfl] at hu
      show u = (ψ a fun i => (zS'.1.1.1 + extend L s' 0 : ℕ → ℝ) (L i),
        scalePath (δ a fun i => (zS'.1.1.1 + extend L s' 0 : ℕ → ℝ) (L i)))
      rw [h3]
      exact hu
    · rintro rfl
      obtain ⟨w', ⟨⟨zS', hz', s', u', hH', -, h3, -⟩, -⟩, rfl⟩ := hx
      have h4 : (fun i => w'.1.1.1 (L i)) = s' := by
        rw [h3]
        exact hs zS' hz' s'
      refine ⟨zS', hz', s', h4 ▸ h2, hH', h3, ?_⟩
      show (ψ a fun i => w'.1.1.1 (L i), scalePath (δ a fun i => w'.1.1.1 (L i))) = _
      rw [h4, h1 zS' hz' s' h3]
  · rintro w' ⟨⟨zS', hz', s', u', hH', hu', h1, h2, h3⟩, -⟩ hw
    have hss : s' = s := by
      have h4 := congrArg (fun x : TotalInf 3 l => fun i => x.1 (L i)) (h1.symm.trans hw)
      exact (hs zS' hz' s').symm.trans (h4.trans (hs zS hz s))
    subst hss
    have h4 : P (headVector l _ w'.1.2) = u' := by
      funext i
      show w'.1.2.1 (L i) = u' i
      rw [h2]
      simp [(selected_apply_eq_zero σ hG hσ hz' i).2, hL.extend_apply]
    have h5 : fderiv ℝ (fun e => ψ a (P e)) (headPoint _ (zS.1.1.1 + extend L s' 0, zS.1.1.2)) =
        (fderiv ℝ (ψ a) s').comp P := by
      have h6 : P (headPoint _ (zS.1.1.1 + extend L s' 0, zS.1.1.2)) = s' := hs zS hz s'
      have h7 := ((hψ a).differentiable (by simp) s').hasFDerivAt
      rw [← h6] at h7
      exact (h7.comp _ P.hasFDerivAt).fderiv.trans (by rw [h6])
    funext i
    rw [scalePath_zero_mulVec, h5, ContinuousLinearMap.comp_apply, h4, hd a s' hsO hH u' hu'
      zS'.2.snd, frameValue, h3]

/-- **Pictures on products.**  Let `G` be the graph of strands (`j = 2`) or beads (`j = 3`) with
the double `σ`, which does not use the coordinates `L`.  Over the part of the product with the zeros
of `H` where these lie in `U`, the maps `ψ a` with the scalings `δ a` give a picture to the cell `J`
when the derivative of `ψ a` on the tangent vectors of the product is `δ a`, the image lies over the
gaps, the entries of `δ a` are positive but for the last one, which is zero only over intervals of
the last direction, and `ψ a` maps the edge of `O` to the edges of the gaps.  For strands the last
entry is always zero, and the level set has dimension two. -/
theorem isPicture_levelPicture {J : Cell} {θ : Fin (l + 1) →o Fin (J.dim + 1)}
    (σ : PBordSimplex r (3 - j) 3 K l) (hG : IsFramedGraph σ w G) (hL : Injective L)
    (hσ : ∀ x ∈ σ.M, ∀ p, extendZero r x.1 (L p) = 0) (hO : IsOpen O) (hOU : O ⊆ U)
    (hψ : ∀ a, ContDiff ℝ ∞ (ψ a)) (hδ : ∀ a, Continuous (δ a))
    (hd : ∀ a, ∀ s ∈ O, H s = 0 → ∀ u, fderiv ℝ H s u = 0 → ∀ v i,
      fderiv ℝ (ψ a) s u i = δ a s i * Φ s (u, v) i)
    (hmem : ∀ a, ∀ s ∈ O, H s = 0 → ∀ y, (ψ a s, y) ∈ J.tubeSpace)
    (hpos : ∀ a, ∀ s ∈ O, H s = 0 → 0 < δ a s 0 ∧ 0 < δ a s 1 ∧ 0 ≤ δ a s 2)
    (hrest : ∀ a, ∀ s ∈ O, H s = 0 → δ a s 2 = 0 → ∀ y, J.InSlab 2 (ψ a s, y))
    (hj : j = 3 ∨ j = 2 ∧ (∀ a s, δ a s 2 = 0) ∧ ∀ s ∈ O, H s = 0 → ∀ f : Fin 2 → ℝ,
      ∃ u, fderiv ℝ H s u = 0 ∧ Φ s (u, 0) 0 = f 0 ∧ Φ s (u, 0) 1 = f 1)
    (hedge : ∀ a, ∀ s ∈ closure O, s ∈ U → s ∉ O → H s = 0 → ∀ y,
      (ψ a s, y) ∈ boxFamily J.I ∧ (J.InSlab 0 (ψ a s, y) ∨ J.InSlab 1 (ψ a s, y))) :
    IsPicture J θ σ.I {z | z ∈ levelProduct L H Φ G ∧ (fun i => z.1.1.1 (L i)) ∈ U}
      (levelPicture L H O ψ δ G) := by
  have hs : ∀ zS ∈ G, ∀ s, (fun i => (zS.1.1.1 + extend L s 0 : ℕ → ℝ) (L i)) = s :=
    fun zS hz s => add_extend_apply_eq σ hG hL hσ hz s
  have hsc : Continuous fun x : TotalInf 3 l => fun i => x.1 (L i) :=
    continuous_pi fun i => (continuous_apply (L i)).comp continuous_fst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, u⟩ ⟨zS, hz, s, hsO, hH, hx, -⟩
    obtain ⟨w, hw, hwx, -⟩ := exists_frameValue_eq (Φ := Φ) σ hG hL hσ hz (hOU hsO) hH
      (map_zero _)
    exact ⟨w, hw, hwx.trans hx.symm⟩
  · exact fun z hz => isSmoothPictureAt_levelPicture σ hG hL hσ hO hψ hδ hd hz
  · rintro ⟨x, u⟩ ⟨zS, hz, s, hsO, hH, hx, rfl⟩
    exact hmem _ s hsO hH _
  · rintro ⟨x, u⟩ ⟨zS, hz, s, hsO, hH, hx, rfl⟩ t ht
    obtain ⟨h0, h1, h2⟩ := hpos zS.2.proj.ofTopology s hsO hH
    have ht' : (0 : ℝ) < t := ht
    have ht1 : (0 : ℝ) ≤ 1 - t := sub_nonneg.2 t.2.2
    rw [det_scalePath]
    positivity
  · rintro ⟨x, u⟩ ⟨zS, hz, s, hsO, hH, hx, rfl⟩
    ext i k
    by_cases h : i = k
    · subst h
      simp [scalePath]
    · simp [scalePath, h]
  · rintro ⟨x, u⟩ ⟨zS, hz, s, hsO, hH, hx, rfl⟩ v
    obtain ⟨h0, h1, h2⟩ := hpos zS.2.proj.ofTopology s hsO hH
    refine ⟨fun i => v i / δ zS.2.proj.ofTopology s i, ?_, ?_⟩
    · simp only [scalePath_zero_mulVec]
      field_simp
    · simp only [scalePath_zero_mulVec]
      field_simp
  · rintro ⟨x, u⟩ ⟨zS, hz, s, hsO, hH, hx, rfl⟩ hdet
    obtain ⟨h0, h1, h2⟩ := hpos zS.2.proj.ofTopology s hsO hH
    have h3 : δ zS.2.proj.ofTopology s 2 = 0 := by
      have h4 := (det_scalePath _ _).symm.trans hdet
      simpa [h0.ne', h1.ne'] using h4
    exact ⟨hrest _ s hsO hH h3 _, fun v => by simp only [scalePath_zero_mulVec, h3, zero_mul]⟩
  · rintro ⟨x, u⟩ ⟨zS, hz, s, hsO, hH, hx, rfl⟩
    obtain rfl : x = _ := hx
    obtain ⟨y, hy, e⟩ := hG.exists_mem hz
    have hcut : ∀ i : Fin 3, 3 - j + (i : ℕ) < 3 →
        ¬ InCut σ.I i (zS.1.1.1 + extend L s 0, zS.1.1.2) := by
      rintro i hi ⟨p, hp⟩
      refine σ.not_mem_interval i hi p hy ?_
      rw [e] at hp
      exact hp
    exact ⟨hcut 0 (by simp; omega), hcut 1 (by simp; omega)⟩
  · rintro ⟨x, u⟩ ⟨zS, hz, s, hsO, hH, hx, rfl⟩ hcut
    obtain rfl : x = _ := hx
    obtain rfl | ⟨rfl, hδ0, hsurj⟩ := hj
    · obtain ⟨y, hy, e⟩ := hG.exists_mem hz
      obtain ⟨p, hp⟩ := hcut
      refine absurd ?_ (σ.not_mem_interval 2 (by simp) p hy)
      rw [e] at hp
      exact hp
    · refine ⟨hrest _ s hsO hH (hδ0 _ s) _, fun w' _ _ _ => ?_, fun f => ?_⟩
      · rw [scalePath_zero_mulVec, hδ0, zero_mul]
      · obtain ⟨h0, h1, -⟩ := hpos zS.2.proj.ofTopology s hsO hH
        obtain ⟨u, hu, hu0, hu1⟩ := hsurj s hsO hH
          ![f 0 / δ zS.2.proj.ofTopology s 0, f 1 / δ zS.2.proj.ofTopology s 1]
        obtain ⟨w', hw', hwx, hw2, hwΦ⟩ := exists_frameValue_eq (Φ := Φ) σ hG hL hσ hz
          (hOU hsO) hH hu
        refine ⟨w', hw', hwx, hw2, ?_, ?_⟩
        · rw [scalePath_zero_mulVec, hwΦ, hu0]
          exact mul_div_cancel₀ _ h0.ne'
        · rw [scalePath_zero_mulVec, hwΦ, hu1]
          exact mul_div_cancel₀ _ h1.ne'
  · rintro x ⟨w', ⟨⟨zS, hz, s, u, hH, hu, hx, -⟩, hU'⟩, rfl⟩ hno W hW hWJ
    have hss : (fun i => w'.1.1.1 (L i)) = s := by
      rw [hx]
      exact hs zS hz s
    rw [hss] at hU'
    have hsO : s ∉ O := fun h => hno (w'.1.1, _) ⟨zS, hz, s, h, hH, hx, rfl⟩ rfl
    by_cases hcl : s ∈ closure O
    · set a := zS.2.proj.ofTopology
      obtain ⟨h1, h2⟩ := hedge a s hcl hU' hsO hH (ExtSimplex.map θ w'.1.1.2.2)
      have hcont : Continuous fun x : TotalInf 3 l =>
          ((ψ a fun i => x.1 (L i), ExtSimplex.map θ x.2.2) : SpacePoint J.dim) :=
        ((hψ _).continuous.comp hsc).prodMk
          ((ExtSimplex.continuous_map θ).comp (continuous_snd.comp continuous_snd))
      have hev := eventually_proj_eq σ hG hσ hz s
      rw [← hx] at hev
      have hxW : (ψ a fun i => w'.1.1.1 (L i), ExtSimplex.map θ w'.1.1.2.2) ∈ W := by
        rw [hss]
        exact hWJ _ h1 h2
      filter_upwards [hev, (hW.preimage hcont).mem_nhds hxW] with x h3 h4
      rintro ⟨x', u'⟩ ⟨zS', hz', s', -, -, hx', rfl⟩ rfl
      obtain rfl : x' = _ := hx'
      have h5 : (fun i => (zS'.1.1.1 + extend L s' 0 : ℕ → ℝ) (L i)) = s' := hs zS' hz' s'
      have h6 : (ψ a fun i => (zS'.1.1.1 + extend L s' 0 : ℕ → ℝ) (L i),
        ExtSimplex.map θ zS'.1.1.2.2) ∈ W := h4
      rw [h5] at h6
      show (ψ zS'.2.proj.ofTopology s', _) ∈ W
      rw [h3 zS' hz' s' rfl]
      exact h6
    · have hxO : (fun i => w'.1.1.1 (L i)) ∈ (closure O)ᶜ := hss.symm ▸ hcl
      filter_upwards [(isClosed_closure.isOpen_compl.preimage hsc).mem_nhds hxO] with x h3
      rintro ⟨x', u'⟩ ⟨zS', hz', s', hsO', -, hx', rfl⟩ rfl
      obtain rfl : x' = _ := hx'
      exact absurd (subset_closure hsO') (hs zS' hz' s' ▸ h3)

end Supplements
