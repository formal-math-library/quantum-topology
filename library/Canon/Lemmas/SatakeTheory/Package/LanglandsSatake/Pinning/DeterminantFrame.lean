import Canon.Lemmas.LanglandsStatement.Satake.CellChart
import Canon.Lemmas.LanglandsStatement.Satake.SubspaceLine
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.MinorFrames

/-!
# Frames of the line of the subspaces on two big cells

On a chart in a frame `g` the tautological subspace of a factor is spanned by the rows of `M g`
with `M` the identity in some columns, and the minors of `M g` are a frame of the line
`det V`.  On the common part of two such charts in one frame the two frames differ by the minor of
the second `M` at the columns of the first, which vanishes at the centre of the second chart when
the columns differ.

## Main results

* `LanglandsSatake.exists_determinantFrames`: frames on the big cells at two translations and
  their quotient.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ClassicalLanglands DerivedGeometry
  LanglandsStatement MatrixRealisation

namespace SatakePackage.LanglandsSatake

attribute [local instance] sectionsAlgebra MatrixRealisation.isOpenImmersion_factorInjection

/-- An affine chart is the spectrum of its functions. -/
theorem fromSpec_opensRange {X : Scheme.{u}} {R : CommRingCat.{u}} (c : Spec R ⟶ X)
    [IsOpenImmersion c] (hU : IsAffineOpen c.opensRange) :
    hU.fromSpec = Spec.map (chartSections c).hom ≫ c := by
  have : IsIso (c.appLE c.opensRange ⊤ (le_preimage_opensRange c)) := by
    rw [← (Iso.inv_comp_eq _).2 (chartSections_appLE c).symm]
    infer_instance
  rw [← cancel_epi (Spec.map (c.appLE c.opensRange ⊤ (le_preimage_opensRange c))),
    ← Category.assoc, ← Spec.map_comp, chartSections_appLE,
    IsAffineOpen.SpecMap_appLE_fromSpec c hU (isAffineOpen_top _) (le_preimage_opensRange c),
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {j : Fin ρ.count} {N : ℕ}

/-- **The chart in a frame as a point of matrices.** -/
theorem fromSpec_frameChart_factorProjection {d : ρ.AmbientDim N}
    {J : ∀ i, Fin (d i) → ρ.Slots i N} (hJ : ∀ i, Function.Injective (J i))
    (g : ∀ i, Matrix.GeneralLinearGroup (ρ.Slots i N) k) (j : Fin ρ.count) :
    ∃ h : IsUnit (((Grassmannian.productNormal J k j).map
        (ρ.frameChartEquiv N k hJ g)).submatrix id (J j)).det,
      (ρ.isAffineOpen_frameChart N k hJ g).fromSpec ≫ ρ.factorProjection j N =
        Grassmannian.chartPoint (k := k) ((Grassmannian.productNormal J k j).map
            (ρ.frameChartEquiv N k hJ g)) (J j) h ≫
          Grassmannian.substitution (d j).1 (RingHom.id k)
            ((g j : Matrix (ρ.Slots j N) (ρ.Slots j N) k).map (algebraMap k k))
            (ρ.map_frame_rightInverse N k g _ j) ≫ ρ.factorInjection j N (d j) := by
  let φ := ρ.frameChartEquiv N k hJ g
  have h : IsUnit (((Grassmannian.productNormal J k j).map φ).submatrix id (J j)).det :=
    ρ.isUnit_det_map_productNormal N k hJ φ j
  refine ⟨h, ?_⟩
  show (ρ.isAffineOpen_frameChart N k hJ g).fromSpec ≫ ρ.ambientFactor N k j =
    _ ≫ _ ≫ latticeFactorι k (ρ.Slots j N) (d j)
  rw [fromSpec_opensRange]
  show (Spec.map _ ≫ ρ.standardChart N k hJ ≫ ρ.frameMap N k g k) ≫ ρ.ambientFactor N k j =
    _
  rw [frameMap, Category.assoc, Category.assoc, ρ.ambientMap_factor, standardChart,
    ← Category.assoc (ρ.ambientPoint N _ _ _),
    ambientPoint_factor, Category.assoc, latticeFactorι_latticeFactorMap, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  exact Grassmannian.point_map φ.toAlgHom _ _ one_pos
    (Grassmannian.isUnit_eval_coordinate (ρ.isUnit_det_productNormal N k hJ j))

section TwoCharts

variable {d : Fin (Fintype.card (ρ.Slots j N) + 1)} {U : (ρ.latticeAmbient N k).left.Opens}
  {hU : IsAffineOpen U}
  {M : Matrix (Fin d) (ρ.Slots j N) Γ((ρ.latticeAmbient N k).left, U)}
  {J : Fin d → ρ.Slots j N} {h : IsUnit (M.submatrix id J).det}
  {g : Matrix (ρ.Slots j N) (ρ.Slots j N) k} {hg : ∃ D, g * D = 1}
  (hq : hU.fromSpec ≫ ρ.factorProjection j N =
    Grassmannian.chartPoint (k := k) M J h ≫
      Grassmannian.substitution d.1 (RingHom.id k) g hg ≫ ρ.factorInjection j N d)

include hq

/-- The chart with its matrix read over its own functions. -/
theorem fromSpec_factorProjection_eq :
    ∃ hC : ∃ D, g.map (algebraMap k Γ((ρ.latticeAmbient N k).left, U)) * D = 1,
      hU.fromSpec ≫ (𝟙 (ρ.latticeAmbient N k) :
          ρ.latticeAmbient N k ⟶ ρ.latticeAmbient N k).left ≫ ρ.factorProjection j N =
        (Grassmannian.chartPoint (k := Γ((ρ.latticeAmbient N k).left, U)) M J h ≫
          Grassmannian.substitution d.1 (algebraMap k Γ((ρ.latticeAmbient N k).left, U))
            (g.map (algebraMap k Γ((ρ.latticeAmbient N k).left, U))) hC) ≫
          ρ.factorInjection j N d := by
  let R := Γ((ρ.latticeAmbient N k).left, U)
  obtain ⟨D, hD⟩ := hg
  have hC : ∃ E, g.map (algebraMap k R) * E = 1 := ⟨D.map (algebraMap k R), by
    rw [← Matrix.map_mul, hD, Matrix.map_one _ (map_zero _) (map_one _)]⟩
  refine ⟨hC, ?_⟩
  rw [Over.id_left, Category.id_comp, hq, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  have h2 := Grassmannian.substitution_comp (d := d.1) (RingHom.id k) g ⟨D, hD⟩ (algebraMap k R)
    (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) R) ⟨1, one_mul 1⟩
    (by rw [Matrix.one_mul]; exact hC)
  simp only [RingHom.comp_id, Matrix.one_mul] at h2
  rw [← h2, ← Category.assoc, chartPoint_substitution_one M J h]

/-- Where a minor of `M g` is a unit the chart is the point of `M g`. -/
theorem isMatrixOn_restrict {W : (ρ.latticeAmbient N k).left.Opens} (hW : IsAffineOpen W)
    (hle : W ≤ U) (a : Fin d → ρ.Slots j N)
    (ha : IsUnit (restrictFun hle
      ((M * g.map (algebraMap k Γ((ρ.latticeAmbient N k).left, U))).submatrix id a).det)) :
    IsMatrixOn (𝟙 (ρ.latticeAmbient N k)) hW d
      ((M * g.map (algebraMap k Γ((ρ.latticeAmbient N k).left, U))).map (restrictFun hle)) := by
  let res : Γ((ρ.latticeAmbient N k).left, U) →ₐ[k] Γ((ρ.latticeAmbient N k).left, W) :=
    restrictSections (ρ.latticeAmbient N k) hle
  have hmap : (M * g.map (algebraMap k _)).map (restrictFun hle) =
      M.map res * g.map (algebraMap k Γ((ρ.latticeAmbient N k).left, W)) := by
    rw [show (restrictFun hle : _ → _) = res from rfl, Matrix.map_mul, Matrix.map_map]
    congr 2
    exact funext res.commutes
  have hJ : IsUnit ((M.map res).submatrix id J).det := by
    rw [Matrix.submatrix_map, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
    exact h.map res
  have ha' : IsUnit ((M.map res *
      g.map (algebraMap k Γ((ρ.latticeAmbient N k).left, W))).submatrix id a).det := by
    rw [← hmap, Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ha
  rw [hmap]
  refine ⟨a, ha', ?_⟩
  rw [Over.id_left, Category.id_comp, ← hU.map_fromSpec hW (homOfLE hle).op, Category.assoc, hq,
    ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ((congrArg (· ≫ _) (Grassmannian.point_map res M _ one_pos
    (Grassmannian.isUnit_eval_coordinate h))).trans ?_)
  exact Grassmannian.chartPoint_substitution (RingHom.comp_id _) g hg _ _ hJ _ ha'

/-- **On the common part of two charts in one frame** the minors differ by the minor of the second
matrix at the columns of the first, a unit there. -/
theorem restrictFun_minor_eq_mul (hone : M.submatrix id J = 1)
    {U' : (ρ.latticeAmbient N k).left.Opens} {hU' : IsAffineOpen U'}
    {M' : Matrix (Fin d) (ρ.Slots j N) Γ((ρ.latticeAmbient N k).left, U')}
    {J' : Fin d → ρ.Slots j N} {h' : IsUnit (M'.submatrix id J').det}
    (hq' : hU'.fromSpec ≫ ρ.factorProjection j N =
      Grassmannian.chartPoint (k := k) M' J' h' ≫
        Grassmannian.substitution d.1 (RingHom.id k) g hg ≫ ρ.factorInjection j N d) :
    IsUnit (restrictFun (inf_le_right : U ⊓ U' ≤ U') (M'.submatrix id J).det) ∧
      ∀ a, restrictFun (inf_le_right : U ⊓ U' ≤ U')
          ((M' * g.map (algebraMap k Γ((ρ.latticeAmbient N k).left, U'))).submatrix id a).det =
        restrictFun (inf_le_right : U ⊓ U' ≤ U') (M'.submatrix id J).det *
          restrictFun (inf_le_left : U ⊓ U' ≤ U) ((M *
            g.map (algebraMap k Γ((ρ.latticeAmbient N k).left, U))).submatrix id a).det := by
  classical
  let A := ρ.latticeAmbient N k
  obtain ⟨D, hD⟩ := hg
  obtain ⟨hC, hqU⟩ := fromSpec_factorProjection_eq hq
  obtain ⟨hC', hqU'⟩ := fromSpec_factorProjection_eq hq'
  have hlocal : ∀ x ∈ U ⊓ U', ∃ (W : A.left.Opens) (hW : W ≤ U ⊓ U'), x ∈ W ∧
      IsUnit (restrictFun (hW.trans inf_le_right) (M'.submatrix id J).det) ∧
      ∀ a, restrictFun (hW.trans inf_le_right)
          ((M' * g.map (algebraMap k Γ(A.left, U'))).submatrix id a).det =
        restrictFun (hW.trans inf_le_right) (M'.submatrix id J).det *
          restrictFun (hW.trans inf_le_left)
            ((M * g.map (algebraMap k Γ(A.left, U))).submatrix id a).det := by
    intro x hx
    obtain ⟨⟨⟨d₀⟩, b⟩, hb⟩ := Opens.mem_iSup.1
      ((ρ.iSup_ambientChart j N).ge (Opens.mem_top x))
    obtain hd : d₀ = d := by
      by_contra hne
      exact inf_preimage_ambientChart_le_bot hU hqU ⟨⟨d₀⟩, b⟩
        (fun e => hne (ULift.up_injective e)) (show x ∈ _ ⊓ _ from ⟨hx.1, hb⟩)
    subst d₀
    obtain ⟨W, hW, hxW, hle⟩ := Opens.isBasis_iff_nbhd.1 A.left.isBasis_affineOpens
      (U := U ⊓ U' ⊓ ρ.ambientChart j N ⟨⟨d⟩, b⟩) (x := x) ⟨hx, hb⟩
    have hl : W ≤ U := hle.trans (inf_le_left.trans inf_le_left)
    have hl' : W ≤ U' := hle.trans (inf_le_left.trans inf_le_right)
    have hu : IsUnit (restrictFun hl
        ((M * g.map (algebraMap k Γ(A.left, U))).submatrix id b).det) := by
      have hbo := (le_inf hl (hle.trans inf_le_right)).trans
        (inf_preimage_ambientChart hU hqU b).le
      rw [← restrictFun_restrictFun (A.left.basicOpen_le _) hbo]
      exact (RingedSpace.isUnit_res_basicOpen A.left.toLocallyRingedSpace.toRingedSpace _).map _
    have hu' : IsUnit (restrictFun hl'
        ((M' * g.map (algebraMap k Γ(A.left, U'))).submatrix id b).det) := by
      have hbo := (le_inf hl' (hle.trans inf_le_right)).trans
        (inf_preimage_ambientChart hU' hqU' b).le
      rw [← restrictFun_restrictFun (A.left.basicOpen_le _) hbo]
      exact (RingedSpace.isUnit_res_basicOpen A.left.toLocallyRingedSpace.toRingedSpace _).map _
    have : Nonempty (Scheme.Opens.toScheme W) := ⟨⟨x, hxW⟩⟩
    have : Nontrivial Γ(A.left, W) := Scheme.component_nontrivial _ W
    obtain ⟨e, G, hG, hGM⟩ := exists_mul_eq_of_chartPoint_eq
      (isMatrixOn_restrict hq hW hl b hu) (isMatrixOn_restrict hq' hW hl' b hu')
    let C := g.map (algebraMap k Γ(A.left, W))
    have hres : ∀ {V : A.left.Opens} (hV : W ≤ V), (g.map (algebraMap k Γ(A.left, V))).map
        (restrictFun hV) = C := fun {V} hV => by
      rw [Matrix.map_map]
      congr 1
      exact funext (restrictSections A hV).commutes
    rw [Matrix.map_mul, Matrix.map_mul, hres hl, hres hl'] at hGM
    have hGM' : M'.map (restrictFun hl') = G * M.map (restrictFun hl) := by
      have h1 : C * D.map (algebraMap k Γ(A.left, W)) = 1 := by
        rw [← Matrix.map_mul, hD, Matrix.map_one _ (map_zero _) (map_one _)]
      have h2 := congrArg (· * D.map (algebraMap k Γ(A.left, W))) hGM
      simpa only [Matrix.mul_assoc, h1, Matrix.mul_one] using h2
    have hdet : restrictFun hl' (M'.submatrix id J).det = G.det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, hGM',
        Matrix.submatrix_mul _ _ id id J Function.bijective_id, Matrix.submatrix_id_id,
        Matrix.submatrix_map, hone, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
    refine ⟨W, hle.trans inf_le_left, hxW, hdet ▸ hG, fun a => ?_⟩
    rw [hdet, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      ← Matrix.submatrix_map, ← Matrix.submatrix_map, Matrix.map_mul, Matrix.map_mul, hres,
      hres,
      hGM', Matrix.mul_assoc, Matrix.submatrix_mul _ _ id id a Function.bijective_id,
      Matrix.submatrix_id_id, Matrix.det_mul]
  choose W hW hxW hunit heq using hlocal
  refine ⟨?_, fun a => A.left.sheaf.eq_of_locally_eq' (fun x : ↥(U ⊓ U') => W x.1 x.2) _
    (fun x => homOfLE (hW x.1 x.2)) (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW x hx⟩) _ _
    fun x => ?_⟩
  · have hle : U ⊓ U' ≤ A.left.basicOpen (M'.submatrix id J).det := fun x hx => by
      have hb := A.left.basicOpen_res (M'.submatrix id J).det
        (homOfLE ((hW x hx).trans inf_le_right)).op
      rw [show A.left.presheaf.map _ _ = restrictFun ((hW x hx).trans inf_le_right) _ from rfl,
        Scheme.basicOpen_of_isUnit _ (hunit x hx)] at hb
      exact (hb.le (hxW x hx)).2
    rw [← restrictFun_restrictFun (A.left.basicOpen_le _) hle]
    exact (RingedSpace.isUnit_res_basicOpen A.left.toLocallyRingedSpace.toRingedSpace _).map _
  · show restrictFun (hW x.1 x.2) _ = restrictFun (hW x.1 x.2) _
    rw [map_mul, restrictFun_restrictFun, restrictFun_restrictFun, restrictFun_restrictFun]
    exact heq x.1 x.2 a

/-- The frame of the minors of a chart. -/
theorem exists_frame_of_chart :
    ∃ e : cocycleSections (ρ.ambientChart j N) (ρ.determinantCocycle j N) U,
      IsFrame (X := ρ.latticeAmbient N k) (ρ.subspaceLine j N)
          (show Γ(ρ.subspaceLine j N, U) from e) ∧
        (∀ a, e.1 ⟨⟨d⟩, a⟩ = restrictFun inf_le_left
          ((M * g.map (algebraMap k Γ((ρ.latticeAmbient N k).left, U))).submatrix id a).det) ∧
        ∀ b : ρ.ChartIndex j N, b.1 ≠ ⟨d⟩ → U ⊓ ρ.ambientChart j N b ≤ ⊥ := by
  obtain ⟨hC, hqU⟩ := fromSpec_factorProjection_eq hq
  obtain ⟨e, he, hec⟩ := exists_frame_minors hU hqU
  refine ⟨e, he, hec, fun b hb => ?_⟩
  exact inf_preimage_ambientChart_le_bot hU hqU b hb

/-- **The frames of two charts in one frame** differ on the common part by a function on the
second, zero when the dimensions differ and otherwise the minor at the columns of the first. -/
theorem exists_frames_of_charts (hone : M.submatrix id J = 1)
    {d' : Fin (Fintype.card (ρ.Slots j N) + 1)} {U' : (ρ.latticeAmbient N k).left.Opens}
    {hU' : IsAffineOpen U'}
    {M' : Matrix (Fin d') (ρ.Slots j N) Γ((ρ.latticeAmbient N k).left, U')}
    {J' : Fin d' → ρ.Slots j N} {h' : IsUnit (M'.submatrix id J').det}
    (hq' : hU'.fromSpec ≫ ρ.factorProjection j N =
      Grassmannian.chartPoint (k := k) M' J' h' ≫
        Grassmannian.substitution d'.1 (RingHom.id k) g hg ≫ ρ.factorInjection j N d') :
    ∃ (eU : Γ(ρ.subspaceLine j N, U)) (eV : Γ(ρ.subspaceLine j N, U'))
      (c : Γ((ρ.latticeAmbient N k).left, U')),
      IsFrame (X := ρ.latticeAmbient N k) (ρ.subspaceLine j N) eU ∧
      IsFrame (X := ρ.latticeAmbient N k) (ρ.subspaceLine j N) eV ∧
      IsUnit (restrictFun (inf_le_right : U ⊓ U' ≤ U') c) ∧
      (ρ.subspaceLine j N).presheaf.map (homOfLE (inf_le_right : U ⊓ U' ≤ U')).op eV =
        restrictFun (inf_le_right : U ⊓ U' ≤ U') c •
          (ρ.subspaceLine j N).presheaf.map (homOfLE (inf_le_left : U ⊓ U' ≤ U)).op eU ∧
      (c = 0 ∨ ∃ e : d = d', c = (M'.submatrix id fun a => J (a.cast (by rw [e]))).det) := by
  classical
  let A := ρ.latticeAmbient N k
  have hempty : ∀ S : A.left.Opens, S ≤ ⊥ → Subsingleton Γ(A.left, S) := fun S hS => by
    rw [le_bot_iff] at hS
    subst hS
    exact CommRingCat.subsingleton_of_isTerminal A.left.sheaf.isTerminalOfEmpty
  obtain ⟨eU, heU, hcU, hbotU⟩ := exists_frame_of_chart hq
  obtain ⟨eV, heV, hcV, hbotV⟩ := exists_frame_of_chart hq'
  by_cases hd : d = d'
  · subst hd
    obtain ⟨hu, heq⟩ := restrictFun_minor_eq_mul hq hone hq'
    refine ⟨eU, eV, _, heU, heV, hu, Subtype.ext (funext fun b => ?_), Or.inr ⟨rfl, rfl⟩⟩
    show restrictFun _ (eV.1 b) = restrictFun inf_le_left
      (restrictFun inf_le_right (M'.submatrix id J).det) * restrictFun _ (eU.1 b)
    by_cases hb : b.1 = ⟨d⟩
    · obtain ⟨_, a⟩ := b
      obtain rfl : _ = ULift.up d := hb
      rw [hcU, hcV, restrictFun_restrictFun, restrictFun_restrictFun,
        ← restrictFun_restrictFun inf_le_right inf_le_left, heq, map_mul, restrictFun_restrictFun,
        restrictFun_restrictFun, restrictFun_restrictFun]
    · have := hempty _ ((inf_le_inf_right _ (inf_le_left : U ⊓ U' ≤ U)).trans (hbotU b hb))
      exact Subsingleton.elim _ _
  · have hT : U ⊓ U' ≤ ⊥ := fun x hx => by
      obtain ⟨b, hb⟩ := Opens.mem_iSup.1 ((ρ.iSup_ambientChart j N).ge (Opens.mem_top x))
      by_cases hbd : b.1 = ⟨d⟩
      · exact hbotV b (fun e => hd (ULift.up_injective (hbd.symm.trans e)))
          (show x ∈ _ ⊓ _ from ⟨hx.2, hb⟩)
      · exact hbotU b hbd (show x ∈ _ ⊓ _ from ⟨hx.1, hb⟩)
    have := hempty _ hT
    refine ⟨eU, eV, 0, heU, heV, isUnit_of_subsingleton _, Subtype.ext (funext fun b => ?_),
      Or.inl rfl⟩
    have := hempty ((U ⊓ U') ⊓ ρ.ambientChart j N b) (inf_le_left.trans hT)
    exact Subsingleton.elim _ _

end TwoCharts

variable [IsAlgClosed k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X} (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j))

/-- **Frames of the line `det V` on the big cells at `t^μ` and `t^y`**: their quotient on the
common part is the restriction of a function on the second cell that vanishes at `t^y` if the
windows of the two translations differ in the factor. -/
theorem exists_determinantFrames {μ y : X →+ ℤ} (hμ : ρ.IsBounded N (P.loopPoint μ))
    (hy : ρ.IsBounded N (P.loopPoint y)) (j : Fin ρ.count)
    (hne : ρ.window N (P.loopPoint μ) j ≠ ρ.window N (P.loopPoint y) j) :
    ∃ (eU : Γ(ρ.subspaceLine j N, cellOpen F μ N))
      (eV : Γ(ρ.subspaceLine j N, cellOpen F y N))
      (h : Γ((ρ.latticeAmbient N k).left, cellOpen F y N)),
      IsFrame (X := ρ.latticeAmbient N k) (ρ.subspaceLine j N) eU ∧
      IsFrame (X := ρ.latticeAmbient N k) (ρ.subspaceLine j N) eV ∧
      IsUnit (restrictFun (inf_le_right : cellOpen F μ N ⊓ cellOpen F y N ≤ _) h) ∧
      (ρ.subspaceLine j N).presheaf.map
          (homOfLE (inf_le_right : cellOpen F μ N ⊓ cellOpen F y N ≤ _)).op eV =
        restrictFun (inf_le_right : cellOpen F μ N ⊓ cellOpen F y N ≤ _) h •
          (ρ.subspaceLine j N).presheaf.map
            (homOfLE (inf_le_left : cellOpen F μ N ⊓ cellOpen F y N ≤ _)).op eU ∧
      ρ.loopClosedPoint N (P.loopPoint y) ∉ (ρ.latticeAmbient N k).left.basicOpen h := by
  classical
  obtain ⟨h₁, hq₁⟩ := fromSpec_frameChart_factorProjection (cellColumns_injective F μ N)
    (cellFrame F N) j
  obtain ⟨h₂, hq₂⟩ := fromSpec_frameChart_factorProjection (cellColumns_injective F y N)
    (cellFrame F N) j
  obtain ⟨eU, eV, c, heU, heV, hu, heq, hc⟩ := exists_frames_of_charts hq₁
    (by rw [Matrix.submatrix_map,
      Grassmannian.productNormal_submatrix (cellColumns_injective F μ N),
      Matrix.map_one _ (map_zero _) (map_one _)]) hq₂
  refine ⟨eU, eV, c, heU, heV, hu, heq, fun hmem => ?_⟩
  rcases hc with rfl | ⟨e, rfl⟩
  · exact ((Scheme.basicOpen_zero (ρ.latticeAmbient N k).left (cellOpen F y N)).le hmem :)
  · obtain ⟨a, ha⟩ : ∃ a, cellColumns F μ N j a ∉ Set.range (cellColumns F y N j) := by
      by_contra! hall
      refine hne ?_
      have hcard : Set.range (cellColumns F μ N j) = Set.range (cellColumns F y N j) :=
        Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.2 hall) (le_of_eq (by
          rw [Set.ncard_range_of_injective (cellColumns_injective F μ N j),
            Set.ncard_range_of_injective (cellColumns_injective F y N j), e]))
          (Set.finite_range _)
      have hrow : ∀ ν : X →+ ℤ,
          Set.range ((cellFrame F N j : Matrix (ρ.Slots j N) (ρ.Slots j N) k).submatrix
            (cellColumns F ν N j) id).row =
          (cellFrame F N j : Matrix (ρ.Slots j N) (ρ.Slots j N) k).row ''
            Set.range (cellColumns F ν N j) := fun ν => by rw [← Set.range_comp]; rfl
      rw [window_loopPoint_eq F μ hμ j, window_loopPoint_eq F y hy j, hrow, hrow, hcard]
    rw [← AlgEquiv.coe_toAlgHom, Matrix.submatrix_map, ← AlgHom.mapMatrix_apply,
      ← AlgHom.map_det,
      loopClosedPoint_eq_centre F y hy] at hmem
    refine (mem_basicOpen_chartSections _ _ _).1 hmem
      ((MvPolynomial.mem_vanishingIdeal_iff (k := k) (K := k)).2 fun x hx => ?_)
    rw [Set.mem_singleton_iff.1 hx, AlgHom.map_det, AlgHom.mapMatrix_apply,
      ← Matrix.submatrix_map]
    refine Matrix.det_eq_zero_of_column_eq_zero (a.cast (by rw [e])) fun i => ?_
    rw [Matrix.submatrix_apply, Matrix.map_apply, id_eq, Fin.cast_cast, Fin.cast_eq_self,
      Grassmannian.productNormal_apply _ _ _ ha, MvPolynomial.aeval_X]

end SatakePackage.LanglandsSatake

end
