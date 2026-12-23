/-
Systems of orientations with the absolute signs under stabilisations.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.CrossingSection
import Canon.Lemmas.FloerApplications.ContactIndependence.DiscsOffDatum
import Canon.Lemmas.FloerApplications.ContactIndependence.StabilisedSystems
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Discs.Proofs.AppendedImages
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.ImageSystems
import Canon.Lemmas.RefinedNotions.SignedNaturality.ProductDiscs.PlacedProducts
import Canon.Lemmas.FurtherProofs.FloerNaturality.CrossingClass.Proofs.KeepsClass

/-!
# Stabilisations and the absolute signs

A system of orientations of a stabilisation is induced when it has the sign of the first system at
the products of discs with the crossing of the new circles.  So do the absolute systems of the two
diagrams, up to signs of the ends.  If every class of discs of the diagram has a product, up to a
constant of its domain, then so has every class of the stabilisation, and the induced systems of
the systems with the absolute signs have them, too.  Products exist in positive genus.

## Main definitions

* `RefinedNotions.SignedNaturality.IsProductRep`: products of discs with the crossing.
* `RefinedNotions.SignedNaturality.HasProducts`: every class has a product.

## Main results

* `RefinedNotions.SignedNaturality.exists_productSign`: the absolute signs of products.
* `RefinedNotions.SignedNaturality.IsProductRep.mul_eq_mul`: the signs of the generators.
* `RefinedNotions.SignedNaturality.hasProducts`: products exist.
* `RefinedNotions.SignedNaturality.isAbsoluteFor_iff_of_isSignedStabilisationMap`: the two systems of a
  stabilisation map have the absolute signs together.
-/

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs FarFloer.ContactIndependence Supplements.ContactIndependence
open FloerTheory.ConjugationDegree FloerTheory.NaturalityStabilisation
open FloerAnalysis.Degeneration (Gen Cls)
open SymmetricProductSpace (points)
open scoped Manifold ContDiff Polynomial Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {J' : D'.StructurePath} {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)}
  {h : K.ConnectedSum ε ≃ₜ D'.Surface}

/-- The tuples of points of a diagram off the disc of a stabilisation. -/
def offDatum (K : StabilisationDatum D J) : Set D.SymProduct :=
  {x | ∀ q ∈ points x, q ∉ K.chart.symm '' closedBall 0 1}

/-- The representative `r'` of a disc of a stabilisation is *the product* of the representative `r`
with the crossing of the new circles wherever `r` is off the disc of the stabilisation, and the
framing `b` for `r` is one for `r'`, too. -/
structure IsProductRep (K : StabilisationDatum D J) (ε : Ioo (0 : ℝ) (1 / 4))
    (h : K.ConnectedSum ε ≃ₜ D'.Surface) (κ : Fin (D.genus + 1 - 1) ↪ Fin (D'.genus + 1 - 1))
    (r : StripRep (D.genus + 1 - 1) D.SymProduct) (r' : StripRep (D'.genus + 1 - 1) D'.SymProduct)
    (b : StripBorder (D.genus + 1 - 1)) : Prop where
  isImageAt {F : D.SymProduct → D'.SymProduct}
    (hF : ∀ x ∈ offDatum K, K.AppendsCrossing ε h x (F x)) {p : ℝ × ℝ} (hp : p ∈ strip)
    (hr : r.map p ∈ offDatum K) : IsImageAt F κ r r' p
  isSplitOff : IsSplitOff κ (r.operator (complexStructurePath D.SymProduct))
    (r'.operator (complexStructurePath D'.SymProduct))
  isFraming : b.IsFraming (r.operator (complexStructurePath D.SymProduct)) (stripSections _)
    (stripTargets _) (stripForms _)
  isFraming_extend : (extendBorder κ b).IsFraming
    (r'.operator (complexStructurePath D'.SymProduct)) (stripSections _) (stripTargets _)
    (stripForms _)

/-- The absolute system of orientations of a diagram. -/
def absoluteSystem (D : AnalyticDiagram X.orientation) : D.Orientations :=
  restrictPaths (discOrientation (isSmoothFamily_diagram D).1 (isSmoothFamily_diagram D).2.1
    (isSmoothFamily_diagram D).2.2) fun _ hJ => D.isTamedPath hJ

/-- It has the absolute signs between the generators of each structure. -/
theorem isAbsoluteFor_absoluteSystem (s : X.SpinClass) : IsAbsoluteFor s (absoluteSystem D) :=
  ⟨1, fun _ _ _ _ _ _ _ _ _ _ _ => (one_mul _).symm⟩

/-- Systems with the absolute signs are those with the ratios of signs of the generators to the
absolute system. -/
theorem isAbsolute_one_iff {o : D.Orientations} {G : Set D.Generator} {η : D.Generator → ℤˣ} :
    IsAbsolute o 1 G η ↔ ∀ x ∈ G, ∀ y ∈ G, ∀ φ : Cls D.lower D.upper x y,
      HasSignRatio (absoluteSystem D) o φ (η x * η y) :=
  ⟨fun H x hx y hy φ I r hI hr b hb =>
    (H x hx y hy φ I hI r b hr hb).trans (congrArg (fun u : ℤˣ => (u : ℤ) * _) (mul_one _)),
    fun H x hx y hy φ I hI r b hr hb => (H x hx y hy φ I r hI hr b hb).trans
      (congrArg (fun u : ℤˣ => (u : ℤ) * _) (mul_one _).symm)⟩

variable {x y : D.Generator} {x' y' : D'.Generator} {φ : Cls D.lower D.upper x y}
  {φ' : Cls D'.lower D'.upper x' y'} {κ : Fin (D.genus + 1 - 1) ↪ Fin (D'.genus + 1 - 1)}
  {r : StripRep (D.genus + 1 - 1) D.SymProduct} {r' : StripRep (D'.genus + 1 - 1) D'.SymProduct}
  {b : StripBorder (D.genus + 1 - 1)} {o : D.Orientations} {o' : D'.Orientations}

/-- The points of a generator are off the disc of a stabilisation. -/
theorem mem_offDatum (x : D.Generator) : x.1 ∈ offDatum K := by
  obtain ⟨_, ⟨p, hp, rfl⟩, _⟩ := x
  intro q hq
  obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hq
  exact notMem_disc (Or.inl (mem_iUnion.2 ⟨k, hp k⟩))

/-- The tuples off the disc are those in the part that the placement carries. -/
theorem offDatum_eq (h : K.ConnectedSum ε ≃ₜ D'.Surface) :
    offDatum K = {x | ∀ q ∈ points x, q ∈ (placedPart h).source} := by
  rw [placedPart_source]
  rfl

/-- **A product is an image at the border.** -/
theorem IsProductRep.isBorderImage (hp : IsProductRep K ε h κ r r' b) (hh : K.IsPlacedBy ε D' J' h)
    (hr : r.IsOver φ) {F : D.SymProduct → D'.SymProduct} (hF : ∀ x, K.AppendsCrossing ε h x (F x)) :
    IsBorderImage F κ r r' := by
  refine isBorderImage_of_forall (U := offDatum K) ?_ ?_ ?_ hr fun p hp' hU =>
    hp.isImageAt (fun x _ => hF x) hp' hU
  · rw [offDatum_eq h]
    exact SymmetricProductSpace.isOpen_setOf_forall_mem (placedPart h).open_source
  · rw [offDatum_eq h]
    exact torus_subset (isAppendedPair_placedPart hh).lower_source
  · rw [offDatum_eq h]
    exact torus_subset (isAppendedPair_placedPart hh).upper_source

/-- **An induced system** has the sign of the first system at a product. -/
theorem IsProductRep.sign_eq (hp : IsProductRep K ε h κ r r' b)
    (hi : IsStabilisedOrientation K ε h o o') (hx : K.AppendsCrossing ε h x.1 x'.1)
    (hy : K.AppendsCrossing ε h y.1 y'.1) (hr : r.IsOver φ) (hr' : r'.IsOver φ') :
    o'.sign φ' (complexStructurePath D'.SymProduct) r' (extendBorder κ b) =
      o.sign φ (complexStructurePath D.SymProduct) r b := by
  obtain ⟨F, hF, ho⟩ := hi
  have hFx : ∀ {x : D.Generator} {x' : D'.Generator}, K.AppendsCrossing ε h x.1 x'.1 →
      F x.1 = x'.1 := fun {x x'} hx => SymmetricProductSpace.ext
    ((points_of_appendsCrossing (hF _ (mem_offDatum x))).trans (points_of_appendsCrossing hx).symm)
  exact ho x y x' y' (hFx hx) (hFx hy) φ φ' κ r r' b hr hr' (fun p hp' hU => hp.isImageAt hF hp' hU)
    hp.isSplitOff hp.isFraming hp.isFraming_extend

omit x y x' y' φ φ' κ r r' b o o' in
/-- **The absolute signs of products** are those of the first discs, up to signs of the ends. -/
theorem exists_productSign (hh : K.IsPlacedBy ε D' J' h) (hgen : D'.genus = D.genus + 1)
    (hg : 0 < D.genus) : ∃ δ : D.SymProduct → ℤˣ, ∀ {x y : D.Generator} {x' y' : D'.Generator},
      K.AppendsCrossing ε h x.1 x'.1 → K.AppendsCrossing ε h y.1 y'.1 →
      ∀ {φ : Cls D.lower D.upper x y} {φ' : Cls D'.lower D'.upper x' y'} {κ r r' b}, r.IsOver φ →
      r'.IsOver φ' → IsProductRep K ε h κ r r' b →
        (absoluteSystem D').sign φ' (complexStructurePath D'.SymProduct) r' (extendBorder κ b) =
          (δ x * δ y : ℤˣ) * (absoluteSystem D).sign φ (complexStructurePath D.SymProduct) r b := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  have hd' : 0 < D'.genus + 1 - 1 := by omega
  have : NeZero (D.genus + 1 - 1) := ⟨hd.ne'⟩
  choose F hF using exists_appendsCrossing (K := K) (ε := ε) (h := h) hgen
  have hFp : ∀ x, (∀ q ∈ points x, q ∈ (placedPart h).source) →
      points (F x) = h (K.newPart ε K.crossing) ::ₘ (points x).map (placedPart h) :=
    fun x _ => points_of_appendsCrossing (hF x)
  obtain ⟨δ, hδ⟩ := SignedNecks.exists_orientsImages_append (isAppendedPair_placedPart hh)
    (by omega) (isSmoothFamily_diagram D).1 (isSmoothFamily_diagram D).2.1
    (isSmoothFamily_diagram D).2.2 (isSmoothFamily_diagram D').1 (isSmoothFamily_diagram D').2.1
    (isSmoothFamily_diagram D').2.2 hFp
    (D.isTamedPath (AnalyticBridge.data D hd).isPath_complexStructurePath)
    (D'.isTamedPath (AnalyticBridge.data D' hd').isPath_complexStructurePath)
  refine ⟨δ, fun {x y x' y'} hx hy φ φ' κ r r' b hr hr' hp => ?_⟩
  have hFx : ∀ {x : D.Generator} {x' : D'.Generator}, K.AppendsCrossing ε h x.1 x'.1 →
      F x.1 = x'.1 := fun {x x'} hx => SymmetricProductSpace.ext
    ((points_of_appendsCrossing (hF _)).trans (points_of_appendsCrossing hx).symm)
  exact hδ x y x' y' (hFx hx) (hFx hy) φ φ' κ r r' b hr hr'
    (hp.isBorderImage hh hr hF) hp.isSplitOff hp.isFraming hp.isFraming_extend

/-- **The signs of the generators** at a product: those of the stabilisation are those of the
diagram, times the sign of the product for the absolute systems. -/
theorem IsProductRep.mul_eq_mul (hp : IsProductRep K ε h κ r r' b)
    (hi : IsStabilisedOrientation K ε h o o') (hx : K.AppendsCrossing ε h x.1 x'.1)
    (hy : K.AppendsCrossing ε h y.1 y'.1) (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (hd : 0 < D.genus + 1 - 1) (hd' : 0 < D'.genus + 1 - 1) {u ρ ρ' : ℤˣ}
    (hu : (absoluteSystem D').sign φ' (complexStructurePath D'.SymProduct) r' (extendBorder κ b) =
      u * (absoluteSystem D).sign φ (complexStructurePath D.SymProduct) r b)
    (ho : HasSignRatio (absoluteSystem D) o φ ρ) (ho' : HasSignRatio (absoluteSystem D') o' φ' ρ') :
    ρ' = u * ρ := by
  have hI := (AnalyticBridge.data D hd).isPath_complexStructurePath
  have hI' := (AnalyticBridge.data D' hd').isPath_complexStructurePath
  have e := hp.sign_eq hi hx hy hr hr'
  rw [ho _ r hI hr b hp.isFraming, ho' _ r' hI' hr' _ hp.isFraming_extend, hu, ← mul_assoc,
    ← Units.val_mul] at e
  have h0 := (absoluteSystem D).sign_eq_one_or φ _ r b hI hr hp.isFraming
  have e' : ρ' * u = ρ := Units.ext (mul_right_cancel₀ (by rcases h0 with h0 | h0 <;> simp [h0]) e)
  rw [← e', mul_left_comm, Int.units_mul_self, mul_one]

/-- Every class of discs of a diagram *has a product* with the crossing of a stabilisation, up to a
constant of its domain. -/
def HasProducts (K : StabilisationDatum D J) (ε : Ioo (0 : ℝ) (1 / 4))
    (h : K.ConnectedSum ε ≃ₜ D'.Surface) : Prop :=
  ∀ ⦃x y : D.Generator⦄ ⦃x' y' : D'.Generator⦄, K.AppendsCrossing ε h x.1 x'.1 →
    K.AppendsCrossing ε h y.1 y'.1 → ∀ φ : Cls D.lower D.upper x y,
      ∃ (f : D.Surface → ℤ) (k : ℤ) (φ₁ : Cls D.lower D.upper x y)
        (φ' : Cls D'.lower D'.upper x' y') (κ : Fin (D.genus + 1 - 1) ↪ Fin (D'.genus + 1 - 1)),
        ∃ r r' b,
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ₁ (fun q => f q + k) ∧ r.IsOver φ₁ ∧
        r'.IsOver φ' ∧ IsProductRep K ε h κ r r' b

/-- **Products exist** when the genus is at least two. -/
theorem hasProducts_of_one_lt (hh : K.IsPlacedBy ε D' J' h) (hgen : D'.genus = D.genus + 1)
    (hg : 1 < D.genus) : HasProducts K ε h := by
  intro x y x' y' hx hy φ
  have hd : 0 < D.genus + 1 - 1 := by omega
  have hd' : 0 < D'.genus + 1 - 1 := by omega
  set P := AnalyticBridge.pointed D hd
  set P' := AnalyticBridge.pointed D' hd'
  have : CompactSpace D.Surface := P.isOfType.compactSpace
  have : ConnectedSpace D.Surface := P.isOfType.connectedSpace
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families D
  obtain ⟨ha', hb', hab'⟩ := RationalGrading.crossing_families D'
  obtain ⟨f, hf⟩ := FloerAnalysis.exists_isDomain φ
  obtain ⟨φ₁, hf₁⟩ := exists_isDomain_add_const ha hb hab (by omega) x.2 y.2 hf
    (-f (K.chart.symm 0))
  obtain ⟨u, hu, rfl, hoff⟩ := exists_disk_notMem_of_eq_zero hg hf₁ (add_neg_cancel _)
  obtain ⟨v, hv, κ, r, r', b, -, hr, hr', him, hsp, hb₁, hb₂⟩ :=
    (isAppendedPair_placedPart hh).exists_productRep ha hb hab P.contMDiff_lower P.contMDiff_upper
      (show D'.genus + 1 - 1 = D.genus + 1 - 1 + 1 by omega) ha' hb' hab' P'.contMDiff_lower
      P'.contMDiff_upper (D.isTamedPath (AnalyticBridge.data D hd).isPath_complexStructurePath) hu
      (fun z q hq => placedPart_source.symm.subset (hoff z q hq)) (points_of_appendsCrossing hx)
      (points_of_appendsCrossing hy)
  exact ⟨f, _, _, Quot.mk _ ⟨v, hv⟩, κ, r, r', b, hf, hf₁, hr, hr', fun {F} hF {p} hp hU =>
    (him F (fun z hz => points_of_appendsCrossing (hF z (offDatum_eq h ▸ hz))) p hp).2, hsp, hb₁,
    hb₂⟩

/-- **Products exist**, in positive genus. -/
theorem hasProducts (hh : K.IsPlacedBy ε D' J' h) (hgen : D'.genus = D.genus + 1)
    (hg : 0 < D.genus) : HasProducts K ε h := by
  obtain hg | hg := (Nat.succ_le_of_lt hg).lt_or_eq
  · exact hasProducts_of_one_lt hh hgen hg
  intro x y x' y' hx hy φ
  obtain ⟨f, hf⟩ := FloerAnalysis.exists_isDomain φ
  obtain ⟨φ', κ, r, r', b, hr, hr', him, hsp, hb, hb'⟩ :=
    exists_productRep_of_genus_eq_one hh hgen hg.symm hx hy φ
  exact ⟨f, 0, φ, φ', κ, r, r', b, hf, by simpa only [add_zero] using hf, hr, hr',
    fun {F} hF {p} _ hU => him F hF p hU, hsp, hb, hb'⟩

/-- **Classes of discs of a stabilisation** are products, up to constants of their domains. -/
theorem HasProducts.exists_isDomain (H : HasProducts K ε h) (hh : K.IsPlacedBy ε D' J' h)
    (hgen : D'.genus = D.genus + 1) (hg : 0 < D.genus) (hx : K.AppendsCrossing ε h x.1 x'.1)
    (hy : K.AppendsCrossing ε h y.1 y'.1) (ψ : Cls D'.lower D'.upper x' y') :
    ∃ (g g' : D'.Surface → ℤ) (k : ℤ) (φ₁ : Cls D.lower D.upper x y)
      (φ' : Cls D'.lower D'.upper x' y') (κ : Fin (D.genus + 1 - 1) ↪ Fin (D'.genus + 1 - 1)),
      ∃ r r' b,
      IsDomain (range ∘ D'.lower) (range ∘ D'.upper) ψ g ∧
      IsDomain (range ∘ D'.lower) (range ∘ D'.upper) φ' g' ∧
      (∀ q ∈ offCurves (range ∘ D'.lower) (range ∘ D'.upper), g' q = g q + k) ∧ r.IsOver φ₁ ∧
      r'.IsOver φ' ∧ IsProductRep K ε h κ r r' b := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  have hd' : 0 < D'.genus + 1 - 1 := by omega
  have : CompactSpace D.Surface := (AnalyticBridge.pointed D hd).isOfType.compactSpace
  have : ConnectedSpace D.Surface := (AnalyticBridge.pointed D hd).isOfType.connectedSpace
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families D
  obtain ⟨ha', hb', hab'⟩ := RationalGrading.crossing_families D'
  have hA := isAppendedPair_placedPart hh
  choose F hF using exists_appendsCrossing (K := K) (ε := ε) (h := h) hgen
  have hFx : ∀ {x : D.Generator} {x' : D'.Generator}, K.AppendsCrossing ε h x.1 x'.1 →
      F x.1 = x'.1 := fun {x x'} hx => SymmetricProductSpace.ext
    ((points_of_appendsCrossing (hF _)).trans (points_of_appendsCrossing hx).symm)
  obtain ⟨g, hψ⟩ := FloerAnalysis.exists_isDomain ψ
  obtain ⟨φ, f, n, hf, hfg⟩ := exists_class_of_isPlacedBy hh hg hx hy hψ
  obtain ⟨f', k, φ₁, φ', κ, r, r', b, hf', hf₁, hr, hr', hp⟩ := H hx hy φ
  obtain ⟨g', hg'⟩ := FloerAnalysis.exists_isDomain φ'
  obtain ⟨φ₂, f₂, n₂, hf₂, hfg₂⟩ := exists_class_of_isPlacedBy hh hg hx hy hg'
  obtain ⟨m, hm⟩ := hA.exists_domain_eq_of_isBorderImage (by omega) (F := F)
    (fun x _ => points_of_appendsCrossing (hF x)) ha hb hab ha' hb' (hFx hx) (hFx hy) hr hr'
    (hp.isBorderImage hh hr hF) hf₁ hg' (fun p hp => hf₂.eventually_eq ha hb hp) (m := -n₂)
    fun p hp _ => by rw [hfg₂ p hp.1]; exact (add_neg_cancel_right _ _).symm
  refine ⟨g, g', n + k + m - n₂, φ₁, φ', κ, r, r', b, hψ, hg', fun q hq => ?_, hr, hr', hp⟩
  obtain ⟨p, hp, hpq⟩ := IsAppendedPair.exists_mem_region (P := AnalyticBridge.pointed D' hd') hA
    ⟨D.basepoint, placedPart_source.symm.subset basepoint_notMem_disc⟩ hq
  have hpo := (Sheet.mem_offCurves_iff (carriesCurves_placedMap hh) hp.1).2
    (connectedComponentIn_subset _ _ hpq)
  have e₁ := hg'.eq_of_mem_connectedComponentIn ha'.isClosed_range hb'.isClosed_range hq hpq
  have e₂ := hψ.eq_of_mem_connectedComponentIn ha'.isClosed_range hb'.isClosed_range hq hpq
  have e₃ := hfg₂ p hp.1
  have e₄ := hfg p hp.1
  have e₅ := hm p hpo
  have e₆ := hf.eqOn hf' hpo
  have e₇ : placedPart h p = placedMap h p := rfl
  rw [e₇] at e₁ e₂
  linarith

/-- **Stabilisations keep the systems with the absolute signs**, when classes have products. -/
theorem HasProducts.isAbsoluteFor_iff (H : HasProducts K ε h) (hh : K.IsPlacedBy ε D' J' h)
    (hgen : D'.genus = D.genus + 1) (hg : 0 < D.genus) (hi : IsStabilisedOrientation K ε h o o')
    {s : X.SpinClass} : IsAbsoluteFor s o ↔ IsAbsoluteFor s o' := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  have hd' : 0 < D'.genus + 1 - 1 := by omega
  obtain ⟨χ, hχ, -, hdom⟩ := exists_ratio_character hg (absoluteSystem D) o
  obtain ⟨χ', hχ', -, hdom'⟩ :=
    exists_ratio_character (D := D') (by omega) (absoluteSystem D') o'
  obtain ⟨δ, hδ⟩ := exists_productSign hh hgen hg
  obtain ⟨E, hE⟩ := exists_generatorEquiv hh
  have hE' : ∀ x, K.AppendsCrossing ε h x.1 (E x).1 := fun x => (hE x _).2 rfl
  have hs : ∀ x, x ∈ D.spinGenerators s ↔ E x ∈ D'.spinGenerators s := fun x =>
    FurtherProofs.CrossingClass.mem_spinGenerators_iff_of_appendsCrossing hh s (hE' x)
  constructor
  · rintro ⟨η, hη⟩
    rw [isAbsolute_one_iff] at hη
    refine ⟨fun x' => δ (E.symm x').1 * η (E.symm x'), isAbsolute_one_iff.2 fun x' hx y' hy ψ => ?_⟩
    obtain ⟨x, rfl⟩ := E.surjective x'
    obtain ⟨y, rfl⟩ := E.surjective y'
    obtain ⟨g, g', k, φ₁, φ', κ, r, r', b, hg₁, hg₂, hk, hr, hr', hp⟩ :=
      H.exists_isDomain hh hgen hg (hE' x) (hE' y) ψ
    have e := hp.mul_eq_mul hi (hE' x) (hE' y) hr hr' hd hd' (hδ (hE' x) (hE' y) hr hr' hp)
      (hη x ((hs x).2 hx) y ((hs y).2 hy) φ₁) (hχ' φ')
    have h₁ := hχ' ψ
    rw [← hdom' ψ φ' g g' k hg₁ hg₂ hk, e, mul_mul_mul_comm] at h₁
    simpa only [E.symm_apply_apply] using h₁
  · rintro ⟨η, hη⟩
    rw [isAbsolute_one_iff] at hη
    refine ⟨fun x => δ x.1 * η (E x), isAbsolute_one_iff.2 fun x hx y hy φ => ?_⟩
    obtain ⟨f, k, φ₁, φ', κ, r, r', b, hf, hf₁, hr, hr', hp⟩ := H (hE' x) (hE' y) φ
    have e := hp.mul_eq_mul hi (hE' x) (hE' y) hr hr' hd hd' (hδ (hE' x) (hE' y) hr hr' hp)
      (hχ φ₁) (hη _ ((hs x).1 hx) _ ((hs y).1 hy) φ')
    have h₁ := hχ φ
    rw [← hdom φ φ₁ f _ k hf hf₁ fun _ _ => rfl] at h₁
    have e' : χ φ₁ = δ x.1 * η (E x) * (δ y.1 * η (E y)) := by
      rw [mul_mul_mul_comm, e, ← mul_assoc, Int.units_mul_self, one_mul]
    rwa [e'] at h₁

/-- **Stabilisation maps** lead from systems with the absolute signs to such systems, and from no
other ones. -/
theorem isAbsoluteFor_iff_of_isSignedStabilisationMap {f : Flavour} {s : X.SpinClass} {ε : ℝ}
    {J' : D'.StructurePath} (hg : 0 < D.genus)
    {m : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D'.integralHomology o' J' f (D'.spinGenerators s)}
    (hm : IsSignedStabilisationMap K ε J' o o' m) : IsAbsoluteFor s o ↔ IsAbsoluteFor s o' :=
  let ⟨hgen, _, _, hh, hi, _⟩ := hm
  (hasProducts hh hgen hg).isAbsoluteFor_iff hh hgen hg hi

end RefinedNotions.SignedNaturality

end
