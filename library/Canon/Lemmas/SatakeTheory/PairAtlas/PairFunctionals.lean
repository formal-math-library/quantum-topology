import Canon.Lemmas.LanglandsStatement.Whittaker.RegularCharacterTransition
import Canon.Lemmas.SatakeTheory.ArcOrbits.ArcLoops
import Canon.Lemmas.SatakeTheory.PairAtlas.Residues
import Canon.Lemmas.SatakeTheory.PairAtlas.TwistCharts

/-!
# The characters of a pair and its twist

A torus bundle with maps of the simple roots gives a character of the bundles of the unipotent
radical. On charts at a point the character evaluates the coordinates of transitions by functionals.
For a pair and its twist at the point these are the same functionals, and on functions with poles at
the point they are coefficients of power series.

## Main results

* `SatakeTheory.HeckeSlices.exists_functionals`: the functionals and the power series.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SplitTorus
open BunUnipotent BunUnipotent.Cospan ClassicalLanglands ClassicalLanglands.CurveBridge
open HopfAlgebra HopfAlgebra.BorelTorus LanglandsStatement
open AlgebraicGeometry.Scheme.Modules (sectionRes resRing sectionRes_smul app_sectionRes)

/-- Where a map of line bundles is an isomorphism, its coefficient in frames is a unit. -/
theorem ClassicalLanglands.CurveBridge.mem_basicOpen_of_app_eq_smul {X : Scheme.{u}}
    {L N : X.Modules} {f : L ⟶ N} {U V : X.Opens} {t : Γ(L, V)} (ht : L.IsTrivializingSection t)
    {n : Γ(N, V)} (hn : N.IsTrivializingSection n) {a : Γ(X, V)} (h : f.app V t = a • n)
    {s : Γ(L, U)} (hs : N.IsTrivializingSection (f.app U s)) {x : X} (hU : x ∈ U) (hV : x ∈ V) :
    x ∈ X.basicOpen a := by
  obtain ⟨b, hb⟩ := (ht (U ⊓ V) inf_le_right).2 (sectionRes L inf_le_left s)
  obtain ⟨r, hr⟩ := (hs (U ⊓ V) inf_le_left).2 (sectionRes N inf_le_right n)
  have h1 : b • resRing (inf_le_right : U ⊓ V ≤ V) a •
      sectionRes N (inf_le_right : U ⊓ V ≤ V) n = sectionRes N inf_le_left (f.app U s) := by
    rw [← sectionRes_smul, ← h, ← app_sectionRes, ← app_sectionRes, ← hb]
    exact (Scheme.Modules.Hom.app_smul f b _).symm
  have h2 : resRing (inf_le_right : U ⊓ V ≤ V) a * (r * b) = 1 := (hn (U ⊓ V) inf_le_right).1 <| by
    refine Eq.trans ?_ ((congrArg (r • ·) h1).trans (hr.trans (one_smul _ _).symm))
    simp only [smul_smul]
    rw [mul_comm, mul_assoc]
  have hx : x ∈ U ⊓ V := ⟨hU, hV⟩
  refine (X.mem_basicOpen a x hV).2 ?_
  rw [← TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (inf_le_right : U ⊓ V ≤ V)) x hx a]
  exact (IsUnit.of_mul_eq_one _ h2).map (X.presheaf.germ (U ⊓ V) x hx).hom

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}

/-- A section of the line of a character is a frame if its value is `1`. -/
theorem isTrivializingSection_of_valueAt_eq_one {P : BorelTorus k H Λ}
    {F : SchemeTorsor P.torusGroup X} {α : Λ} {U : X.left.Opens} (hU : IsAffineOpen U)
    {σ : affineBase (chartAlg X.hom U) ⟶ F.tot} (hσ : σ ≫ F.proj = chartι hU)
    {e : Γ(F.associatedBundle (FDComod.character k α), U)}
    (he : valueAt σ (top_le_preimage hσ) (lineFunction e) = 1) :
    Scheme.Modules.IsTrivializingSection _ e := by
  have hσ' := (Category.assoc (openToChart hU) _ _).trans
    ((congrArg (openToChart hU ≫ ·) hσ).trans (openToChart_chartι hU))
  obtain ⟨g, hg, -⟩ := existsUnique_translation_section F _ hσ'
  have h₀ := isTrivializingSection_frame F hσ' hg α
  obtain ⟨r, rfl⟩ := (h₀ U le_rfl).2 e
  refine isTrivializingSection_smul ?_ (.of_mul_eq_one _
    ((valueAt_lineFunction_smul hU hσ _ r _).symm.trans he))
  exact (Scheme.Modules.sectionRes_self _ _).symm ▸ h₀

variable {P : Pinning k H Λ} [IsSmoothProjectiveCurve X.hom] {x : testScheme (.of k k) ⟶ X}
  {w w' : CharacterPair P X} {l₀ : Λ →+ ℤ}

/-- The values of multiples of a section over the first chart. -/
theorem exists_app_eq (K : TwistCharts w w' x l₀) (α : P.simpleRoots) (v : K.R) (h h') :
    ∃ q q', valueAt (affineMap K.a₀ ≫ K.charts.sect₀) h (lineFunction q) = v ∧
      valueAt (affineMap K.a₀ ≫ K.charts'.sect₀) h' (lineFunction q') = v ∧
      ((w.map α).app (K.U₀ ⊓ K.U₁) q : Γ(Scheme.canonicalBundle X.hom, K.U₀ ⊓ K.U₁)) =
        (w'.map α).app (K.U₀ ⊓ K.U₁) q' := by
  have hs := K.charts.sect₀_proj.trans K.chart₀_eq
  have hs' := K.charts'.sect₀_proj.trans K.chart₀_eq'
  obtain ⟨e, he⟩ := (bijective_valueAt_lineFunction (α := α.1) K.isAffineOpen₀ _ hs
    (top_le_preimage hs)).2 1
  obtain ⟨e', he'⟩ := (bijective_valueAt_lineFunction (α := α.1) K.isAffineOpen₀ _ hs'
    (top_le_preimage hs')).2 1
  have hK : IsAffineOpen (K.U₀ ⊓ K.U₁) := K.basicOpen_t ▸ K.isAffineOpen₀.basicOpen K.t
  have hv {F : SchemeTorsor P.toBorelTorus.torusGroup X}
      {c : TwoCharts Λ X F K.R₀ K.R₁ K.R K.a₀ K.a₁} (hc : c.chart₀ = chartι K.isAffineOpen₀)
      {e : Γ(F.associatedBundle (FDComod.character k α.1), K.U₀)} {h₀}
      (he : valueAt c.sect₀ h₀ (lineFunction e) = 1) (h) :
      valueAt (affineMap K.a₀ ≫ c.sect₀) h (lineFunction ((show Γ(X.left, K.U₀ ⊓ K.U₁) from v) •
        sectionRes _ (inf_le_left : K.U₀ ⊓ K.U₁ ≤ K.U₀) e)) = v := by
    refine (valueAt_lineFunction_smul hK (sect₀_res_proj K.isAffineOpen₀ hK c hc) h _ _).trans ?_
    rw [valueAt_sectionRes_left c h h₀, he, map_one]
    exact mul_one _
  refine ⟨_, _, hv K.chart₀_eq he h, hv K.chart₀_eq' he' h', ?_⟩
  rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, app_sectionRes, app_sectionRes,
    K.map_eq α e e' _ _ (he.trans he'.symm)]

variable {D : PointedCover x} (c : TwoCharts Λ X w.torsor D.R₀ D.R₁ D.R D.a₀ D.a₁)
  (hc₀ : c.chart₀ = chartι D.isAffineOpen₀) (hc₁ : c.chart₁ = chartι D.isAffineOpen₁)

include hc₀ hc₁ in
/-- The values of multiples of a section over the second chart, for a pair without zeros at the
point. -/
theorem exists_coefficient (hw : ∀ p, w.IsRegularAt (x.left p)) (α : P.simpleRoots) :
    ∃ o : D.R₁, (∀ p, x.left p ∈ X.left.basicOpen (o : Γ(X.left, D.U₁))) ∧ ∀ (v : D.R) h, ∃ q,
      valueAt (affineMap D.a₀ ≫ c.sect₀) h (lineFunction q) =
          c.point (Multiplicative.ofAdd α.1) * v ∧
        (w.map α).app (D.U₀ ⊓ D.U₁) q = (show Γ(X.left, D.U₀ ⊓ D.U₁) from D.a₁ o * v) •
          sectionRes _ inf_le_right (Scheme.canonicalDifferential X.hom D.U₁ D.coordinate) := by
  have hs := c.sect₁_proj.trans hc₁
  obtain ⟨e, he : valueAt c.sect₁ _ (lineFunction e) = 1⟩ :=
    (bijective_valueAt_lineFunction (α := α.1) D.isAffineOpen₁ _ hs (top_le_preimage hs)).2 1
  have hd := D.isCoordinate.isGenerator D.isAffineOpen₁
  obtain ⟨o, ho⟩ := (hd D.U₁ le_rfl).2 ((w.map α).app D.U₁ e)
  have ho' : (w.map α).app D.U₁ e = o • Scheme.canonicalDifferential X.hom D.U₁ D.coordinate :=
    ho.symm.trans (congrArg (o • ·) (Scheme.Modules.sectionRes_self _ _))
  have hD : IsAffineOpen (D.U₀ ⊓ D.U₁) := D.basicOpen_t ▸ D.isAffineOpen₀.basicOpen D.t
  refine ⟨o, fun p ↦ ?_, fun v h ↦ ⟨(show Γ(X.left, D.U₀ ⊓ D.U₁) from v) •
    sectionRes _ (inf_le_right : D.U₀ ⊓ D.U₁ ≤ D.U₁) e, ?_, ?_⟩⟩
  · obtain ⟨U, hU, s, hs'⟩ := hw p α
    exact mem_basicOpen_of_app_eq_smul (isTrivializingSection_of_valueAt_eq_one D.isAffineOpen₁ hs
      he) hd ho' hs' hU (D.le_preimage trivial)
  · refine (valueAt_lineFunction_smul hD (sect₀_res_proj D.isAffineOpen₀ hD c hc₀) h _ _).trans ?_
    rw [valueAt_sectionRes_right c h (top_le_preimage hs), he, map_one, mul_one]
    exact mul_comm _ _
  · rw [Scheme.Modules.Hom.app_smul, app_sectionRes, ho', sectionRes_smul, smul_smul]
    exact congrArg (· • _) (mul_comm _ _)

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : IsReductive k H) {U₀ U₁ : X.left.Opens} {r : Γ(Scheme.canonicalBundle X.hom, U₀ ⊓ U₁) → k}
  {ψ : (bunUnipotentStack P.toBorelTorus X w.torsor).toBasedCategory ⥤ᵇ
    (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
  {ψ' : (bunUnipotentStack P.toBorelTorus X w'.torsor).toBasedCategory ⥤ᵇ
    (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}

include hG in
/-- **The characters of a pair without zeros at a point and of its twist there** evaluate the
coordinates of transitions by the same functionals. On functions with a pole at the point these are
coefficients of power series. -/
theorem exists_functionals (K : TwistCharts w w' x l₀) (hw : ∀ p, w.IsRegularAt (x.left p))
    (hr : IsCechTrace U₀ U₁ r) (hψ : IsCharacterOn P w.map ψ U₀ U₁ r)
    (hψ' : IsCharacterOn P w'.map ψ' U₀ U₁ r) :
    ∃ (l : P.simpleRoots → Module.Dual k K.R) (a : P.simpleRoots → H ⧸ P.radical)
      (q : P.simpleRoots → PowerSeries k),
      (∀ α, a α ∈ P.radicalGrading α.1 ∧ a α ≠ 0 ∧ IsUnit (q α)) ∧
      K.ReadsCoordinates K.charts ψ l a ∧ K.ReadsCoordinates K.charts' ψ' l a ∧
      ∀ (μ : Λ →+ ℤ) (α : P.simpleRoots) (j : ℕ),
        l α ((K.charts.point * K.power (-μ)) (Multiplicative.ofAdd α.1) * K.a₁ K.coordinate ^ j) =
          if (j : ℤ) < μ α.1 then PowerSeries.coeff (μ α.1 - 1 - j).toNat (q α) else 0 := by
  obtain ⟨t, ht, h⟩ := hr.exists_forall_isCharacterOn_iff hG P K.isAffineOpen₀ K.isAffineOpen₁
    K.sup_eq_top
  obtain ⟨l, -, hl, hread⟩ := ((h _ _).1 hψ).exists_readsCoordinates hG K.charts K.chart₀_eq
    K.chart₁_eq ht
  obtain ⟨l', -, hl', hread'⟩ := ((h _ _).1 hψ').exists_readsCoordinates hG K.charts'
    K.chart₀_eq' K.chart₁_eq' ht
  choose ξ a ha _ using fun α : P.simpleRoots ↦ exists_isSimpleRootCoordinate P hG α.2
  obtain ⟨ε, z, hz, hε, -, hres⟩ := ht.exists_residue (D := K.toPointedCover)
  have hK : IsAffineOpen (K.U₀ ⊓ K.U₁) := K.basicOpen_t ▸ K.isAffineOpen₀.basicOpen K.t
  have hx := top_le_preimage (sect₀_res_proj K.isAffineOpen₀ hK K.charts K.chart₀_eq)
  have hx' := top_le_preimage (sect₀_res_proj K.isAffineOpen₀ hK K.charts' K.chart₀_eq')
  obtain rfl : l = l' := funext fun α ↦ LinearMap.ext fun v ↦ by
    obtain ⟨q, q', e, e', h⟩ := exists_app_eq K α v hx hx'
    rw [← e, hl, h, ← hl' α q' hx', e, e']
  choose o ho hv using exists_coefficient K.charts K.chart₀_eq K.chart₁_eq hw
  refine ⟨l, fun α ↦ P.toBorelTorus.radicalRestriction (a α), fun α ↦ -(PowerSeries.C z * ε (o α)),
    fun α ↦ ⟨(ha α).radicalRestriction_mem_grading, fun h ↦ ?_, ?_⟩, hread ξ a ha, hread' ξ a ha,
    fun μ α j ↦ ?_⟩
  · obtain ⟨v, hv⟩ := (ha α).exists_toForm_eq_one hG α.2
    exact zero_ne_one ((map_zero _).symm.trans ((congrArg _ h.symm).trans hv))
  · exact (((isUnit_iff_ne_zero.2 hz).map PowerSeries.C).mul (hε _ (ho α))).neg
  · obtain ⟨q, e, e'⟩ := hv α ((K.isUnit_coordinate.unit ^ (-(μ α.1 - j)) : (K.R)ˣ) : K.R) hx
    have h1 : K.power (-μ) (Multiplicative.ofAdd α.1) * K.a₁ K.coordinate ^ j =
        ((K.isUnit_coordinate.unit ^ (-(μ α.1 - j)) : (K.R)ˣ) : K.R) := by
      refine (congrArg (_ * ·) (Units.val_pow_eq_pow_val K.isUnit_coordinate.unit j).symm).trans ?_
      refine (Units.val_mul _ _).symm.trans (congrArg Units.val ?_)
      refine (congrArg (_ * ·) (zpow_natCast _ j).symm).trans ((zpow_add _ _ _).symm.trans ?_)
      exact congrArg (_ ^ ·) (show -μ α.1 + (j : ℤ) = -(μ α.1 - j) by ring)
    rw [MonoidHom.mul_apply, mul_assoc, h1, ← e, hl, e', hres, map_neg, PowerSeries.coeff_C_mul,
      show μ α.1 - 1 - j = μ α.1 - j - 1 by ring]
    simp only [sub_pos]
    split_ifs <;> simp

end SatakeTheory.HeckeSlices
