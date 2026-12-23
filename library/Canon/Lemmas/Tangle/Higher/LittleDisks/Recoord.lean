import Canon.Lemmas.Tangle.Higher.AffineFamily
import Canon.Lemmas.Tangle.Higher.Colimit.Family

/-!
# Framed tangles read in other coordinates

A framed tangle in `ℝ^r × ℝ^e × ℝ^n` can be read in `ℝ^r' × ℝ^e' × ℝ^n` when `r + e = r' + e'`:
the coordinates in which it is not cut are renamed.  New intervals are given in the directions in
which it is not cut, which it has to avoid.

## Main definitions

* `HigherTangle.TangSimplex.recoord`: the tangle in the new coordinates.
-/

open scoped ContDiff

namespace RealGrassmannian

variable {d d' : ℕ} {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']

/-- The image of a plane under an isometry of Euclidean spaces. -/
noncomputable def transport (h : d = d') (R : E ≃ₗᵢ[ℝ] E') (P : RealGrassmannian d E) :
    RealGrassmannian d' E' :=
  ⟨(P.toSubmodule.map (R.toLinearEquiv : E →ₗ[ℝ] E')).starProjection,
    isStarProjection_starProjection, by
      rw [Submodule.range_starProjection]
      exact (LinearEquiv.finrank_map_eq R.toLinearEquiv P.toSubmodule).trans (P.2.2.trans h)⟩

/-- The plane of the image. -/
theorem toSubmodule_transport (h : d = d') (R : E ≃ₗᵢ[ℝ] E') (P : RealGrassmannian d E) :
    (transport h R P).toSubmodule = P.toSubmodule.map (R.toLinearEquiv : E →ₗ[ℝ] E') :=
  Submodule.range_starProjection _

/-- The image of a plane under an isometry is continuous in the plane. -/
theorem continuous_transport (h : d = d') (R : E ≃ₗᵢ[ℝ] E') :
    Continuous (transport h R) := by
  refine Continuous.subtype_mk ?_ _
  have key : ∀ P : RealGrassmannian d E,
      (P.toSubmodule.map (R.toLinearEquiv : E →ₗ[ℝ] E')).starProjection =
        (R.toContinuousLinearEquiv : E →L[ℝ] E') ∘L P.1 ∘L
          (R.symm.toContinuousLinearEquiv : E' →L[ℝ] E) := fun P => by
    ext x
    refine (Submodule.starProjection_map_apply R P.toSubmodule x).trans ?_
    have hP : P.toSubmodule.starProjection = P.1 :=
      (ContinuousLinearMap.IsStarProjection.ext_iff isStarProjection_starProjection P.2.1).2
        (Submodule.range_starProjection _)
    rw [hP]
    rfl
  simp only [key]
  exact continuous_const.clm_comp (continuous_subtype_val.clm_comp continuous_const)

end RealGrassmannian

namespace HigherBord

variable {r d r' d' l : ℕ} (ι : Fin r ⊕ Fin d ≃ Fin r' ⊕ Fin d')

/-- The point whose coordinate `i` is the coordinate `ι i` of the given one. -/
def Total.recoord (x : Total r' d' l) : Total r d l :=
  (fun i => Sum.elim x.1 x.2.1 (ι (Sum.inl i)), fun j => Sum.elim x.1 x.2.1 (ι (Sum.inr j)), x.2.2)

/-- The renaming of coordinates on the ambient space. -/
noncomputable def Ambient.recoord : Ambient r' d' l →L[ℝ] Ambient r d l :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e => (fun i => Sum.elim e.1 e.2.1 (ι (Sum.inl i)),
        fun j => Sum.elim e.1 e.2.1 (ι (Sum.inr j)), e.2.2)
      map_add' := fun e f => by
        have h : ∀ i, Sum.elim (e + f).1 (e + f).2.1 i =
            Sum.elim e.1 e.2.1 i + Sum.elim f.1 f.2.1 i := by rintro (i | i) <;> rfl
        refine Prod.ext (funext fun i => h _) (Prod.ext (funext fun i => h _) rfl)
      map_smul' := fun c e => by
        have h : ∀ i, Sum.elim (c • e).1 (c • e).2.1 i = c • Sum.elim e.1 e.2.1 i := by
          rintro (i | i) <;> rfl
        refine Prod.ext (funext fun i => h _) (Prod.ext (funext fun i => h _) rfl) }

/-- A coordinate of a renamed point. -/
theorem Ambient.elim_recoord (e : Ambient r' d' l) (i : Fin r ⊕ Fin d) :
    Sum.elim (Ambient.recoord ι e).1 (Ambient.recoord ι e).2.1 i = Sum.elim e.1 e.2.1 (ι i) := by
  rcases i with i | i <;> rfl

/-- Renaming back. -/
theorem Ambient.recoord_recoord_symm (e : Ambient r d l) :
    Ambient.recoord ι (Ambient.recoord ι.symm e) = e := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)
  · exact (Ambient.elim_recoord ι.symm e _).trans
      (congrArg (Sum.elim e.1 e.2.1) (ι.symm_apply_apply (Sum.inl i)))
  · exact (Ambient.elim_recoord ι.symm e _).trans
      (congrArg (Sum.elim e.1 e.2.1) (ι.symm_apply_apply (Sum.inr i)))

/-- The renamed family in the ambient space. -/
theorem Total.image_recoord (M : Set (Total r d l)) :
    Total.toAmbient '' (Total.recoord ι ⁻¹' M) =
      Ambient.recoord ι ⁻¹' (Total.toAmbient '' M) := by
  ext e
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, rfl⟩
  · rintro ⟨y, hy, hye⟩
    have hs : y.2.2.1 = e.2.2 := congrArg (fun z : Ambient r d l => z.2.2) hye
    refine ⟨(e.1, e.2.1, y.2.2), ?_, Prod.ext rfl (Prod.ext rfl hs)⟩
    have he : Total.toAmbient (e.1, e.2.1, y.2.2) = e := Prod.ext rfl (Prod.ext rfl hs)
    have h : Total.recoord ι (e.1, e.2.1, y.2.2) = y :=
      Total.toAmbient_injective ((congrArg (Ambient.recoord ι) he).trans hye.symm)
    exact h ▸ hy

/-- Renaming coordinates is continuous. -/
theorem Total.continuous_recoord :
    Continuous (Total.recoord ι : Total r' d' l → Total r d l) := by
  have h : ∀ i, Continuous fun x : Total r' d' l => Sum.elim x.1 x.2.1 i := by
    rintro (i | i)
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  exact (continuous_pi fun i => h _).prodMk
    ((continuous_pi fun i => h _).prodMk (continuous_snd.comp continuous_snd))

/-- Renaming back a point. -/
theorem Total.recoord_recoord_symm (x : Total r d l) :
    Total.recoord ι (Total.recoord ι.symm x) = x :=
  Total.toAmbient_injective (Ambient.recoord_recoord_symm ι x.toAmbient)

/-- Submersivity in renamed coordinates. -/
theorem IsSubmersiveOnAt.recoord {q : ℕ} {G G' : Type*} [AddCommGroup G] [Module ℝ G]
    [AddCommGroup G'] [Module ℝ G'] {p : Ambient r d l →ₗ[ℝ] G} {p' : Ambient r' d' l →ₗ[ℝ] G'}
    {T : Submodule ℝ G} {T' : Submodule ℝ G'} (L : G ≃ₗ[ℝ] G')
    (hp : ∀ e, p' e = L (p (Ambient.recoord ι e))) (hT : ∀ w, L w ∈ T' ↔ w ∈ T)
    {M : Set (Total r d l)} {x : Total r' d' l}
    (h : IsSubmersiveOnAt q (Total.toAmbient '' M) p T (Total.recoord ι x).toAmbient) :
    IsSubmersiveOnAt q (Total.toAmbient '' (Total.recoord ι ⁻¹' M)) p' T' x.toAmbient := by
  have hdim : Module.finrank ℝ (Ambient r d l) = Module.finrank ℝ (Ambient r' d' l) := by
    have hι := Fintype.card_congr ι
    simp only [Fintype.card_sum, Fintype.card_fin] at hι
    rw [finrank_ambient, finrank_ambient]
    omega
  rw [Total.image_recoord]
  refine IsSubmersiveOnAt.preimage_linear (Ambient.recoord ι) (by rw [hdim]) h
    (fun K _ y => ⟨Ambient.recoord ι.symm y, 0, K.zero_mem,
      ((add_zero _).trans (Ambient.recoord_recoord_symm ι y)).symm⟩)
    (fun K hK w' hw' => ?_) fun e' he' => ?_
  · obtain ⟨e, he, hpe⟩ := hK (L.symm w') ((hT _).1 (by rwa [L.apply_symm_apply]))
    refine ⟨Ambient.recoord ι.symm e, by rwa [Ambient.recoord_recoord_symm], ?_⟩
    rw [hp, Ambient.recoord_recoord_symm, hpe, L.apply_symm_apply]
  · rw [hp]
    exact (hT _).2 he'

end HigherBord

namespace HigherTangle

open HigherBord

section FramingTransport

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']

/-- The image of a framed subset under an isometry of Euclidean spaces that carries the base plane
to the new one. -/
noncomputable def Framing.transport {c c' : ℕ} (h : c = c') (R : E ≃ₗᵢ[ℝ] E') {M : Set E}
    {M' : Set E'} (hM : M' = R.symm ⁻¹' M) {P₀ : Submodule ℝ E} {P₀' : Submodule ℝ E'}
    (hP : P₀.map (R.toLinearEquiv : E →ₗ[ℝ] E') = P₀')
    (F : Framing (StableFraming.self _) c M P₀) : Framing (StableFraming.self _) c' M' P₀' :=
  Framing.ofEuclidean
    (isSubmanifold := fun x hx => by
      subst hM h
      obtain ⟨G, hG⟩ := F.exists_isLocalEquation _ hx
      exact ⟨_, hG.comp_linear (R.symm.toContinuousLinearEquiv : E' →L[ℝ] E) fun y => by
        obtain ⟨e, he⟩ := hG.2.1 y
        exact ⟨R e, by simpa using he⟩⟩)
    (toFun := fun x t => RealGrassmannian.transport h R (F.toFun ⟨R.symm x, hM.subset x.2⟩ t))
    (continuous_toFun := by
      have h1 : Continuous fun p : ↥M' × unitInterval =>
          ((⟨R.symm (p.1 : E'), hM.subset p.1.2⟩ : M), p.2) :=
        ((R.symm.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
          _).prodMk continuous_snd
      exact (RealGrassmannian.continuous_transport h R).comp (F.continuous_toFun.comp h1))
    (map_zero := fun x => by
      obtain ⟨x, hx⟩ := x
      subst hM h
      obtain ⟨G, hG⟩ := F.exists_isLocalEquation _ hx
      have ht := tangentSpace_preimage_linear (R.symm.toContinuousLinearEquiv : E' →L[ℝ] E)
        (x' := x) hx hG fun y => by
          obtain ⟨e, he⟩ := hG.2.1 y
          exact ⟨R e, by simpa using he⟩
      rw [RealGrassmannian.toSubmodule_transport, F.map_zero_eq ⟨R.symm x, hx⟩,
        Submodule.map_orthogonal_equiv]
      refine congrArg _ (Eq.trans ?_ ht.symm)
      exact Submodule.map_equiv_eq_comap_symm R.toLinearEquiv _)
    (map_one := fun x => by
      rw [RealGrassmannian.toSubmodule_transport, F.map_one, hP])

end FramingTransport

section Recoord

variable {r d r' d' e e' n l : ℕ}

/-- A coordinate of a vector with its coordinates renamed. -/
theorem piLpCongrLeft_symm_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (v : EuclideanSpace ℝ κ) (i : ι) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm v i = v (e i) := by
  simp [LinearIsometryEquiv.piLpCongrLeft_symm]

/-- The fibres of a family read in other coordinates. -/
theorem fibre_recoord (ι : Fin r ⊕ Fin d ≃ Fin r' ⊕ Fin d') (M : Set (Total r d l))
    (s : ExtSimplex l) :
    fibre (Total.recoord ι ⁻¹' M) s =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ι).symm ⁻¹' fibre M s := by
  ext v
  have h : ∀ i, Sum.elim (fun i => v (Sum.inl i)) (fun j => v (Sum.inr j)) (ι i) =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ι).symm v i := fun i => by
    rw [piLpCongrLeft_symm_apply]
    rcases ι i with i | i <;> rfl
  refine iff_of_eq (congrArg (· ∈ M) ?_)
  exact Prod.ext (funext fun i => h _) (Prod.ext (funext fun i => h _) rfl)

/-- The base plane in other coordinates. -/
theorem map_basePlane_recoord (ι : Fin r ⊕ Fin (e + n) ≃ Fin r' ⊕ Fin (e' + n))
    (hι : ∀ j : Fin n, ι (Sum.inr (Fin.natAdd e j)) = Sum.inr (Fin.natAdd e' j)) :
    (basePlane r e n).map ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ι).toLinearEquiv :
      EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin r' ⊕ Fin (e' + n))) =
        basePlane r' e' n := by
  refine (Submodule.map_equiv_eq_comap_symm _ _).trans (Submodule.ext fun v => ?_)
  refine forall_congr' fun j => ?_
  rw [← hι j]
  exact iff_of_eq (congrArg (· = 0) (piLpCongrLeft_symm_apply ι v _))

variable {K : Fin (e + n) → ℕ} {K' : Fin (e' + n) → ℕ}

/-- The coordinates from a cut direction on, before and after renaming. -/
def cutIndexEquiv (e e' : ℕ) (i : Fin n) :
    {j : Fin (e' + n) // Fin.natAdd e' i ≤ j} ≃ {j : Fin (e + n) // Fin.natAdd e i ≤ j} where
  toFun j := ⟨⟨j.1 - e' + e, by have := j.1.2; have := Fin.le_def.1 j.2; simp at this; omega⟩, by
    have := Fin.le_def.1 j.2; simp at this; exact Fin.le_def.2 (by simp; omega)⟩
  invFun j := ⟨⟨j.1 - e + e', by have := j.1.2; have := Fin.le_def.1 j.2; simp at this; omega⟩, by
    have := Fin.le_def.1 j.2; simp at this; exact Fin.le_def.2 (by simp; omega)⟩
  left_inv j := Subtype.ext (Fin.ext (by
    have := Fin.le_def.1 j.2; simp at this ⊢; omega))
  right_inv j := Subtype.ext (Fin.ext (by
    have := Fin.le_def.1 j.2; simp at this ⊢; omega))

/-- Renaming preserves the codimension. -/
theorem add_eq_of_equiv (ι : Fin r ⊕ Fin (e + n) ≃ Fin r' ⊕ Fin (e' + n)) : r + e = r' + e' := by
  have := Fintype.card_congr ι
  simp only [Fintype.card_sum, Fintype.card_fin] at this
  omega

/-- The renamed coordinates from a cut direction on. -/
theorem cutProj_recoord (ι : Fin r ⊕ Fin (e + n) ≃ Fin r' ⊕ Fin (e' + n))
    (hι : ∀ j : Fin n, ι (Sum.inr (Fin.natAdd e j)) = Sum.inr (Fin.natAdd e' j)) (i : Fin n)
    (v : Ambient r' (e' + n) l) :
    cutProj r' (e' + n) l (Fin.natAdd e' i) v =
      ((LinearEquiv.funCongrLeft ℝ ℝ (cutIndexEquiv e e' i)).prodCongr (LinearEquiv.refl ℝ _))
        (cutProj r (e + n) l (Fin.natAdd e i) (Ambient.recoord ι v)) := by
  refine Prod.ext (funext fun j => ?_) rfl
  obtain ⟨j, hj⟩ := j
  induction j using Fin.addCases with
  | left j =>
    have := Fin.le_def.1 hj
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  | right j =>
    have h : ((cutIndexEquiv e e' i) ⟨Fin.natAdd e' j, hj⟩).1 = Fin.natAdd e j :=
      Fin.ext (by simp [cutIndexEquiv]; omega)
    change _ = Sum.elim v.1 v.2.1 (ι (Sum.inr ((cutIndexEquiv e e' i) ⟨Fin.natAdd e' j, hj⟩).1))
    rw [h, hι]
    rfl

variable (σ : TangSimplex r e n K l) (ι : Fin r ⊕ Fin (e + n) ≃ Fin r' ⊕ Fin (e' + n))
  (hι : ∀ j : Fin n, ι (Sum.inr (Fin.natAdd e j)) = Sum.inr (Fin.natAdd e' j))
  (I : ∀ i, IntSimplex (K' i) l)

/-- The framed tangle `σ` read in other coordinates, with other intervals in the directions in
which it is not cut. -/
noncomputable def TangSimplex.recoord
    (hbox : ∀ x, Total.recoord ι x ∈ σ.M → x.2 ∈ boxFamily I)
    (hbdd : Bornology.IsBounded (Prod.fst '' (Total.recoord ι ⁻¹' σ.M)))
    (hproper : ∀ Q, Q ⊆ boxFamily I → IsCompact Q →
      IsCompact (Total.recoord ι ⁻¹' σ.M ∩ Prod.snd ⁻¹' Q))
    (hwall : ∀ x, Total.recoord ι x ∈ σ.M → ∀ (i : Fin e') j,
      ¬((I (Fin.castAdd n i)).a j x.2.2 ≤ x.2.1 (Fin.castAdd n i) ∧
        x.2.1 (Fin.castAdd n i) ≤ (I (Fin.castAdd n i)).b j x.2.2))
    (hcut : ∀ (i : Fin n) j, ∃ j', (σ.I (Fin.natAdd e i)).a j' = (I (Fin.natAdd e' i)).a j ∧
      (σ.I (Fin.natAdd e i)).b j' = (I (Fin.natAdd e' i)).b j) :
    TangSimplex r' e' n K' l where
  I := I
  M := Total.recoord ι ⁻¹' σ.M
  subset_box := hbox
  isBounded := hbdd
  isClosed x hx hx' :=
    have : LocallyCompactSpace (ExtSimplex l) := ExtSimplex.isLocallyCompactSpace l
    mem_of_mem_closure_of_isCompact_inter_preimage (isOpen_boxes I) hproper hx hx'
  proper := hproper
  submersion x hx := IsSubmersiveOnAt.recoord ι (LinearEquiv.refl ℝ _) (fun _ => rfl)
    (fun _ => Iff.rfl) (σ.submersion _ hx)
  cut_submersive i j x hx h1 h2 := by
    induction i using Fin.addCases with
    | left i => exact absurd ⟨h1, h2⟩ (hwall x hx i j)
    | right i =>
      obtain ⟨j', ha, hb⟩ := hcut i j
      have hx' : (Total.recoord ι x).2.1 (Fin.natAdd e i) = x.2.1 (Fin.natAdd e' i) :=
        congrArg (Sum.elim x.1 x.2.1) (hι i)
      exact IsSubmersiveOnAt.recoord ι _ (cutProj_recoord ι hι i) (fun w => Iff.rfl)
        (σ.cut_submersive (Fin.natAdd e i) j' _ hx (by rw [ha, hx']; exact h1)
          (by rw [hb, hx']; exact h2))
  framing s := (σ.framing s).transport (add_eq_of_equiv ι)
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ι) (fibre_recoord ι σ.M s)
    (map_basePlane_recoord ι hι)
  continuous_framing := (RealGrassmannian.continuous_transport (add_eq_of_equiv ι) _).comp
    (σ.continuous_framing.comp (((((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ι).symm.continuous.comp
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).subtype_mk
          fun p => (fibre_recoord ι σ.M p.1.1.2).subset p.1.2).prodMk continuous_snd))

end Recoord

end HigherTangle
