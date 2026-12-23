import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Representable
import Canon.Lemmas.ClassicalLanglands.LocalFrame.AffineSubscheme
import Canon.Lemmas.LanglandsStatement.Satake.AmbientPoints
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.PluckerPullback

/-!
# Frames of the pulled determinant line given by matrices

A morphism to the lattice ambient is near each point, in one factor, the point of a matrix with an
invertible minor.  The minors of the matrix are a frame of the determinant line pulled back; two
matrices of one morphism differ by an invertible factor, and the frames by its determinant.

## Main definitions

* `LanglandsSatake.pulledDeterminantLine`: the determinant line pulled back along a morphism.

## Main results

* `LanglandsSatake.exists_frame_chartPoint`: the frame of the minors.
* `LanglandsSatake.map_eq_smul_of_minors`: two such frames differ by the factor of the minors.
* `LanglandsSatake.exists_chartPoint_near`: matrices exist near every point.
* `LanglandsSatake.exists_mul_eq_of_chartPoint_eq`: two matrices of one point.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ClassicalLanglands DerivedGeometry
  LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {j : Fin ρ.count} {N : ℕ} {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra MatrixRealisation.isOpenImmersion_factorInjection

/-- The determinant line of the `j`-th factor pulled back along a morphism, as a cocycle line. -/
abbrev pulledDeterminantLine (j : Fin ρ.count) (f : X ⟶ ρ.latticeAmbient N k) : X.left.Modules :=
  cocycleLine (fun a => f.left ⁻¹ᵁ ρ.ambientChart j N a)
    (preimageCocycle f.left (ρ.determinantCocycle j N))

/-- The determinant line pulled back is a line bundle. -/
theorem hasFrames_pulledDeterminantLine (j : Fin ρ.count) (f : X ⟶ ρ.latticeAmbient N k) :
    HasFrames (pulledDeterminantLine j f) :=
  hasFrames_preimageCocycle f (ρ.iSup_ambientChart j N) (ρ.determinantCocycle_self j N)
    (ρ.determinantCocycle_mul j N)

variable {f : X ⟶ ρ.latticeAmbient N k} {U : X.left.Opens} {hU : IsAffineOpen U}
  {d : Fin (Fintype.card (ρ.Slots j N) + 1)}

/-- A morphism is on `U` the point of the matrix `M` in the factor `j`. -/
def IsMatrixOn (f : X ⟶ ρ.latticeAmbient N k) (hU : IsAffineOpen U)
    (d : Fin (Fintype.card (ρ.Slots j N) + 1)) (M : Matrix (Fin d) (ρ.Slots j N) Γ(X.left, U)) :
    Prop :=
  ∃ (J : Fin d → ρ.Slots j N) (h : IsUnit (M.submatrix id J).det),
    hU.fromSpec ≫ f.left ≫ ρ.factorProjection j N =
      Grassmannian.chartPoint (k := k) M J h ≫ ρ.factorInjection j N d

variable {M : Matrix (Fin d) (ρ.Slots j N) Γ(X.left, U)}

omit [HopfAlgebra k H] in
/-- The substitution of the identity does not change the point of a matrix, read over the ring of
functions. -/
theorem chartPoint_substitution_one {ι : Type u} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (M : Matrix (Fin n) ι Γ(X.left, U)) (J : Fin n → ι) (h : IsUnit (M.submatrix id J).det)
    (h1 : ∃ D, (1 : Matrix ι ι Γ(X.left, U)) * D = 1) :
    Grassmannian.chartPoint (k := Γ(X.left, U)) M J h ≫
        Grassmannian.substitution n (algebraMap k Γ(X.left, U)) 1 h1 =
      Grassmannian.chartPoint (k := k) M J h := by
  refine (Grassmannian.chartPoint_substitution (k := k) (RingHom.ext fun _ => rfl) 1 h1 M J h J
    (by simpa using h)).trans ?_
  congr 1
  simp

/-- The charts of other dimensions do not meet the open. -/
theorem IsMatrixOn.le_bot (hM : IsMatrixOn f hU d M) {a : ρ.ChartIndex j N} (ha : a.1 ≠ ⟨d⟩) :
    U ⊓ f.left ⁻¹ᵁ ρ.ambientChart j N a ≤ ⊥ := by
  obtain ⟨J, h, hq⟩ := hM
  exact inf_preimage_ambientChart_le_bot hU (C := 1) (hC := ⟨1, one_mul 1⟩)
    (by rw [chartPoint_substitution_one]; exact hq) a ha

/-- **The frame of the minors.** -/
theorem exists_frame_chartPoint (hM : IsMatrixOn f hU d M) :
    ∃ e : cocycleSections (fun a => f.left ⁻¹ᵁ ρ.ambientChart j N a)
        (preimageCocycle f.left (ρ.determinantCocycle j N)) U,
      IsFrame (pulledDeterminantLine j f) (show Γ(pulledDeterminantLine j f, U) from e) ∧
        ∀ J, e.1 ⟨⟨d⟩, J⟩ = restrictFun inf_le_left (M.submatrix id J).det := by
  obtain ⟨J, h, hq⟩ := hM
  have := exists_frame_minors hU (C := 1) (hC := ⟨1, one_mul 1⟩) (M₀ := M) (J₀ := J) (h₀ := h)
    (f := f) (d := d) (by rw [chartPoint_substitution_one]; exact hq)
  simpa only [Matrix.mul_one] using this

/-- **Frames of minors differ by the factor of the minors.** -/
theorem map_eq_smul_of_minors {U' : X.left.Opens}
    {M' : Matrix (Fin d) (ρ.Slots j N) Γ(X.left, U')} (hM : IsMatrixOn f hU d M)
    {e : cocycleSections (fun a => f.left ⁻¹ᵁ ρ.ambientChart j N a)
      (preimageCocycle f.left (ρ.determinantCocycle j N)) U}
    (he : ∀ J, e.1 ⟨⟨d⟩, J⟩ = restrictFun inf_le_left (M.submatrix id J).det)
    {e' : cocycleSections (fun a => f.left ⁻¹ᵁ ρ.ambientChart j N a)
      (preimageCocycle f.left (ρ.determinantCocycle j N)) U'}
    (he' : ∀ J, e'.1 ⟨⟨d⟩, J⟩ = restrictFun inf_le_left (M'.submatrix id J).det)
    {T : X.left.Opens} (hT : T ≤ U) (hT' : T ≤ U') (c : Γ(X.left, T))
    (hc : ∀ J, restrictFun hT' (M'.submatrix id J).det =
      c * restrictFun hT (M.submatrix id J).det) :
    (pulledDeterminantLine j f).presheaf.map (homOfLE hT').op
        (show Γ(pulledDeterminantLine j f, U') from e') =
      c • (pulledDeterminantLine j f).presheaf.map (homOfLE hT).op
        (show Γ(pulledDeterminantLine j f, U) from e) := by
  refine Subtype.ext (funext fun a => ?_)
  show restrictFun _ (e'.1 a) = restrictFun inf_le_left c * restrictFun _ (e.1 a)
  by_cases ha : a.1 = ⟨d⟩
  · obtain ⟨_, J⟩ := a
    obtain rfl : _ = ULift.up d := ha
    rw [he, he', restrictFun_restrictFun, restrictFun_restrictFun,
      ← restrictFun_restrictFun hT' inf_le_left, ← restrictFun_restrictFun hT inf_le_left, hc,
      map_mul]
  · have := (le_bot_iff.1 ((inf_le_inf_right _ hT).trans (hM.le_bot ha)))
    have : Subsingleton Γ(X.left, T ⊓ f.left ⁻¹ᵁ ρ.ambientChart j N a) := by
      rw [this]
      exact CommRingCat.subsingleton_of_isTerminal X.left.sheaf.isTerminalOfEmpty
    exact Subsingleton.elim _ _

/-- A matrix restricts to smaller affine opens. -/
theorem IsMatrixOn.map (hM : IsMatrixOn f hU d M) {T : X.left.Opens} (hT : IsAffineOpen T)
    (h : T ≤ U) : IsMatrixOn f hT d (M.map (restrictFun h)) := by
  obtain ⟨J, hJ, hq⟩ := hM
  let φ : Γ(X.left, U) →ₐ[k] Γ(X.left, T) := restrictSections X h
  have h' : IsUnit ((M.map φ).submatrix id J).det := by
    rw [Matrix.submatrix_map, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
    exact hJ.map φ
  refine ⟨J, h', ?_⟩
  rw [← hU.map_fromSpec hT (homOfLE h).op, Category.assoc, hq, ← Category.assoc]
  exact congrArg (· ≫ ρ.factorInjection j N d)
    (Grassmannian.point_map φ M _ one_pos (Grassmannian.isUnit_eval_coordinate hJ))

variable (j f) in
/-- **Near every point a morphism is the point of a matrix.** -/
theorem exists_chartPoint_near {W : X.left.Opens} {x : X.left} (hx : x ∈ W) :
    ∃ (U : X.left.Opens) (hU : IsAffineOpen U) (_ : x ∈ U) (_ : U ≤ W)
      (d : Fin (Fintype.card (ρ.Slots j N) + 1))
      (M : Matrix (Fin d) (ρ.Slots j N) Γ(X.left, U)), IsMatrixOn f hU d M := by
  obtain ⟨⟨⟨d⟩, J⟩, hJ⟩ := Opens.mem_iSup.1
    ((ρ.iSup_ambientChart j N).ge (show f.left x ∈ (⊤ : (ρ.latticeAmbient N k).left.Opens) from
      trivial))
  obtain ⟨U, hU, hxU, hUle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
    (U := W ⊓ f.left ⁻¹ᵁ ρ.ambientChart j N ⟨⟨d⟩, J⟩) (x := x) ⟨hx, hJ⟩
  let c := Proj.awayι (Grassmannian.grading k (ρ.Slots j N) d) _
    (Grassmannian.coordinate_mem_grading (k := k) J) one_pos ≫ ρ.factorInjection j N d
  have hrange : Set.range (hU.fromSpec ≫ f.left ≫ ρ.factorProjection j N) ⊆ Set.range c := by
    rintro _ ⟨w, rfl⟩
    have hw : hU.fromSpec w ∈ U := hU.range_fromSpec.le ⟨w, rfl⟩
    obtain ⟨y, hy, hy'⟩ := (hUle hw).2
    obtain ⟨z, rfl⟩ : y ∈ Set.range (Proj.awayι (Grassmannian.grading k (ρ.Slots j N) d) _
        (Grassmannian.coordinate_mem_grading (k := k) J) one_pos) := by
      rw [← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι]
      exact hy
    exact ⟨z, hy'⟩
  have hfac := IsOpenImmersion.lift_fac c _ hrange
  have hbase : IsOpenImmersion.lift c _ hrange ≫
      Proj.awayι (Grassmannian.grading k (ρ.Slots j N) d) _
        (Grassmannian.coordinate_mem_grading (k := k) J) one_pos ≫
      Grassmannian.toBase k (ρ.Slots j N) d =
        Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, U))) := by
    rw [← latticeFactorι_hom, ← fromSpec_comp_hom X hU]
    refine Eq.trans ?_ ((congrArg (hU.fromSpec ≫ f.left ≫ ·)
      (Over.w (Limits.Pi.π (fun j : Fin ρ.count => latticeFactor k (ρ.Slots j N)) j))).trans
        (congrArg (hU.fromSpec ≫ ·) (Over.w f)))
    have := congrArg (· ≫ (latticeFactor k (ρ.Slots j N)).hom) hfac
    simp only [c, Category.assoc] at this
    exact this
  obtain ⟨M, h, hM⟩ := Grassmannian.exists_chartPoint_eq J (IsOpenImmersion.lift c _ hrange) hbase
  refine ⟨U, hU, hxU, hUle.trans inf_le_left, d, M, J, h, ?_⟩
  rw [← hM, Category.assoc]
  exact hfac.symm

/-- **Two matrices of one morphism** on a non-empty open have one size and differ by an invertible
factor. -/
theorem exists_mul_eq_of_chartPoint_eq [Nontrivial Γ(X.left, U)]
    {d' : Fin (Fintype.card (ρ.Slots j N) + 1)}
    {M' : Matrix (Fin d') (ρ.Slots j N) Γ(X.left, U)} (hM : IsMatrixOn f hU d M)
    (hM' : IsMatrixOn f hU d' M') :
    ∃ (e : d = d') (g : Matrix (Fin d') (Fin d') Γ(X.left, U)),
      IsUnit g.det ∧ M' = g * (e ▸ M) := by
  obtain ⟨J, h, hq⟩ := hM
  obtain ⟨J', h', hq'⟩ := hM'
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum Γ(X.left, U)))
  have hd : d = d' := latticeFactorι_eq k (ρ.Slots j N)
    (congrArg (fun m : Spec Γ(X.left, U) ⟶ (latticeFactor k (ρ.Slots j N)).left => m p)
      (hq.symm.trans hq'))
  subst hd
  refine ⟨rfl, (M'.submatrix id J') * (M.submatrix id J')⁻¹, ?_⟩
  have he := (cancel_mono (ρ.factorInjection j N d)).1 (hq.symm.trans hq')
  have h'' := Grassmannian.isUnit_minor_of_chartPoint_eq he
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_nonsing_inv]
    exact h'.mul h''.ringInverse
  · have key := Grassmannian.normalize_eq_of_chartPoint_eq (k := k) (M := M) (M' := M') (J := J')
      (h := h'') (h' := h') ((Grassmannian.point_eq_point M _ _ _ _ _ _).trans he)
    rw [Matrix.mul_assoc]
    show M' = M'.submatrix id J' * ((M.submatrix id J')⁻¹ * M)
    rw [key, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h', Matrix.one_mul]

end SatakePackage.LanglandsSatake

end
