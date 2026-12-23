import Canon.Lemmas.LanglandsTheory.Hecke.DiscOfTuple
import Canon.Lemmas.LanglandsTheory.Tori.OnePointDisc
import Canon.Lemmas.LanglandsStatement.Hecke.DiscMaps
import Canon.Lemmas.MainEquivalence.Parabolic.ProductAlgebras
import Canon.Lemmas.MainEquivalence.Push.LineSections
import Canon.Lemmas.SatakeTheory.Factorisation.DiscCover
import Canon.Lemmas.SatakeTheory.Factorisation.TorsorPieces
import Canon.MainEquivalence.FramedPoint

/-!
# Power series around points of a curve with coordinates

Let the points of a tuple over an algebra `A` be finitely many points of a curve whose graphs do not
meet, with repetitions. The disc around the tuple is the disjoint union of those around the points.
If these lie in affine opens with coordinates, a function on the disc is a tuple of power series
over `A`, and one on the punctured disc is a tuple of Laurent series.

## Main results

* `SatakeTheory.MainEquivalence.bijective_of_isPieces`: functions on an affine scheme in pieces.
* `SatakeTheory.MainEquivalence.exists_discRing_series`: functions on the disc as series.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke LanglandsTheory.PointsDescend
  SatakeTheory.OpenWindow SatakeTheory.Factorisation
open LanglandsTheory (pointDiscIdeal_eq_discKer_of_card)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open MainEquivalence (bijective_pi_comp_symm lineMonoidEquiv lineMonoidEquiv_comp)
open scoped MonObj PowerSeries LaurentSeries

namespace SatakeTheory.MainEquivalence

/-- The functions on an affine scheme in pieces are those on the pieces. -/
theorem bijective_of_isPieces {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
    {α : Type} {S : α → Type u} [∀ a, CommRing (S a)] [∀ a, Algebra k (S a)]
    {f : ∀ a, R →ₐ[k] S a} (h : IsPieces fun a ↦ algHomEquivSpec (f a)) :
    Function.Bijective fun r a ↦ f a r := by
  refine ⟨fun r r' e ↦ ?_, fun s ↦ ?_⟩
  · refine (lineMonoidEquiv (k := k)).symm.injective (h.hom_ext fun a ↦ ?_)
    refine (lineMonoidEquiv (k := k)).injective ?_
    rw [lineMonoidEquiv_comp, lineMonoidEquiv_comp, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply]
    exact congrFun e a
  · obtain ⟨l, hl⟩ := h.exists_desc fun a ↦ (lineMonoidEquiv (k := k)).symm (s a)
    refine ⟨lineMonoidEquiv l, funext fun a ↦ ?_⟩
    refine (lineMonoidEquiv_comp (f a) l).symm.trans ?_
    rw [hl, MulEquiv.apply_symm_apply]

/-- The image of an ideal under a composite of three maps. -/
theorem map_comp_comp_toRingHom {k R S T U : Type*} [CommSemiring k] [Semiring R] [Semiring S]
    [Semiring T] [Semiring U] [Algebra k R] [Algebra k S] [Algebra k T] [Algebra k U] (I : Ideal R)
    (f : R →ₐ[k] S) (g : S →ₐ[k] T) (h : T →ₐ[k] U) :
    I.map ((h.comp g).comp f).toRingHom = (I.map (g.comp f).toRingHom).map h.toRingHom :=
  (Ideal.map_map (g.comp f).toRingHom h.toRingHom).symm

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

section Pieces

variable {A : CommAlgCat.{u} k} {J : Type u} [Fintype J] {z : J → (testScheme A ⟶ X)}
  (hz : AreApart z) {s : Finset (testScheme A ⟶ X)} (hs : ∀ q, q ∈ s ↔ ∃ c, q = z c)

include hz hs

/-- The functions on the disc around points apart are those on the discs around the points. -/
theorem bijective_pointDiscs {p : Finset (testScheme A ⟶ X)} {hp : p ⊆ s}
    {u : J → Finset (testScheme A ⟶ X)} {hu : ∀ c, u c ⊆ {z c}} (hup : ∀ c, u c ⊆ p)
    (f : ∀ c, (⟨A, s, p, hp⟩ : PuncturedDiscData X) ⟶ ⟨A, {z c}, u c, hu c⟩)
    (hf : ∀ c, (f c).map = 𝟙 A) :
    Function.Bijective fun r c ↦ (functionsFunctor.map (f c)).hom r := by
  let e := (Fintype.equivFin J).symm
  have hs' (q) : q ∈ s ↔ ∃ a, q ∈ ({z (e a)} : Finset (testScheme A ⟶ X)) := by
    rw [hs, e.surjective.exists]
    exact exists_congr fun a ↦ Finset.mem_singleton.symm
  have hoff (a b) (hab : a ≠ b) (q) (hq : q ∈ ({z (e a)} : Finset (testScheme A ⟶ X))) (q')
      (hq' : q' ∈ ({z (e b)} : Finset (testScheme A ⟶ X))) :
      LiesOffGraphs (fun _ : PUnit.{1} ↦ q.left) (𝟙 _) q'.left := by
    obtain rfl := Finset.mem_singleton.1 hq
    obtain rfl := Finset.mem_singleton.1 hq'
    exact hz (e.injective.ne hab)
  have h : IsPieces fun a ↦ functionsTestHom X (f (e a)) :=
    ⟨isOpenImmersion_puncturedPiece hs' hoff (fun a ↦ f (e a)) fun a ↦ hf (e a),
      exists_mem_puncturedPiece hs' hoff (fun a ↦ hup (e a)) (fun a ↦ f (e a)) fun a ↦ hf (e a),
      eq_of_puncturedPiece_eq hs' hoff (fun a ↦ f (e a)) fun a ↦ hf (e a)⟩
  have h' := bijective_of_isPieces h
  refine ⟨fun r r' hr ↦ h'.1 (funext fun a ↦ congrFun hr (e a)), fun t ↦ ?_⟩
  obtain ⟨r, hr⟩ := h'.2 fun a ↦ t (e a)
  refine ⟨r, funext fun c ↦ ?_⟩
  obtain ⟨a, rfl⟩ := e.surjective c
  exact congrFun hr a

/-- The discs around the points as parts of the disc, and the punctured discs. -/
theorem exists_pointDiscs :
    ∃ (f : ∀ c, (⟨A, s, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X) ⟶ pointDisc (z c))
      (f' : ∀ c, punctureAll (⟨A, s, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X) ⟶
        punctureAll (pointDisc (z c))),
      (∀ c, (f c).map = 𝟙 A) ∧ (∀ c, (f' c).map = 𝟙 A) ∧
      (Function.Bijective fun r c ↦ (functionsFunctor.map (f c)).hom r) ∧
      Function.Bijective fun r c ↦ (functionsFunctor.map (f' c)).hom r := by
  have hid (p : testScheme A ⟶ X) : testHom (𝟙 A) ≫ p = p := by
    rw [PuncturedDiscData.testHom_id]
    exact Category.id_comp p
  have hzs (c : J) : z c ∈ s := (hs _).2 ⟨c, rfl⟩
  refine ⟨fun c ↦
    { map := 𝟙 A
      exists_eq := fun q hq ↦ ⟨z c, hzs c, (hid _).trans (Finset.mem_singleton.1 hq).symm⟩
      mem_punctured := fun p hp ↦ (Finset.notMem_empty p hp).elim }, fun c ↦
    { map := 𝟙 A
      exists_eq := fun q hq ↦ ⟨z c, hzs c, (hid _).trans (Finset.mem_singleton.1 hq).symm⟩
      mem_punctured := fun p hp ↦ ?_ }, fun _ ↦ rfl, fun _ ↦ rfl,
    bijective_pointDiscs hz hs (u := fun _ ↦ ∅) (fun _ ↦ subset_rfl) _ fun _ ↦ rfl,
    bijective_pointDiscs hz hs (u := fun c ↦ {z c})
      (fun c ↦ Finset.singleton_subset_iff.2 (hzs c)) _ fun _ ↦ rfl⟩
  obtain ⟨b, rfl⟩ := (hs p).1 hp
  rw [hid]
  by_cases hb : c = b
  · exact .inl (Finset.mem_singleton.2 (congrArg z hb.symm))
  · refine .inr fun t ⟨q, hq⟩ ↦ ?_
    obtain rfl := Finset.mem_singleton.1 hq
    exact hz hb t PUnit.unit

end Pieces

section Curve

variable {D : PuncturedDiscData X} {I : Type u} [Fintype I] {x : I → (testScheme D.algebra ⟶ X)}
  (hall : ∀ p ∈ D.points, ∃ i, x i = p) {c : discFunctions D ≃ₐ[k] discRing x}
  (hc : CommRingCat.ofHom c.symm.toAlgHom.toRingHom =
    (isSubtuple_of_covers hall).discMap ≫ toPuncturedAt D.tuple D.puncturedLabels)

include hc

/-- The disc in the curve. -/
theorem equiv_comp_discι {b : testScheme (functionsFunctor.obj D) ⟶ X ⊗ testScheme D.algebra}
    (hb : IsDiscToCurve D (𝟙 _) b) : algHomEquivSpec c.symm.toAlgHom ≫ discι x = b := by
  obtain ⟨i, hi, hp⟩ := exists_eq_toDisc_comp hb
  have h₃ := IsDiscInclusion.discMap_comp (isSubtuple_of_covers hall)
    (isDiscInclusion_discInclusion x) hi
  have h₄ : (X ◁ testHom (𝟙 D.algebra)).left = testMap (X := X) (𝟙 (testScheme D.algebra)) := by
    rw [PuncturedDiscData.testHom_id]
    rfl
  refine Over.OverMorphism.ext ?_
  rw [hp, Over.comp_left, Over.comp_left, Over.comp_left, h₄, toDisc_left_eq]
  refine (congrArg (fun f ↦ Spec.map f ≫ discInclusion x) hc).trans ?_
  rw [Spec.map_comp, Category.assoc, h₃]
  exact (Category.assoc _ _ _).symm

variable {z : testScheme D.algebra ⟶ X} {f : D ⟶ pointDisc z} (hf : f.map = 𝟙 _)
  {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  (hD : IsDiscIn V (pointDisc z))

include hf

/-- The functions on a disc as series at one of its points. -/
theorem algHomEquivSpec_series_comp_discι : algHomEquivSpec (((openSeries hD hV hs).toAlgHom.comp
    (functionsFunctor.map f).hom).comp c.symm.toAlgHom) ≫ discι x =
      seriesOn hV hs hD ≫ pointDiscι z := by
  obtain ⟨b, hb⟩ := exists_isDiscToCurve D
  have h₁ := hb.functionsTestHom_comp f
  rw [(Category.id_comp f.map).trans hf] at h₁
  rw [algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc, Category.assoc,
    equiv_comp_discι hall hc hb]
  exact congrArg (_ ≫ ·) (discToCurve_eq h₁ (isDiscToCurve_pointDiscι z))

/-- The functions that vanish on the graph of a point of the disc: at this point they are the
multiples of the coordinate, and everything at points apart from it. -/
theorem map_pointDiscIdeal_series (hz : ∃ i, x i = z) (i : I) :
    (x i = z → (pointDiscIdeal x i).map (((openSeries hD hV hs).toAlgHom.comp
      (functionsFunctor.map f).hom).comp c.symm.toAlgHom).toRingHom =
        Ideal.span {PowerSeries.X}) ∧
    (LiesOffGraphs (fun _ : PUnit.{1} ↦ z.left) (𝟙 _) (x i).left →
      (pointDiscIdeal x i).map (((openSeries hD hV hs).toAlgHom.comp
        (functionsFunctor.map f).hom).comp c.symm.toAlgHom).toRingHom = ⊤) := by
  have h (p : testScheme D.algebra ⟶ X) : testHom f.map ≫ p = p := by
    rw [hf, PuncturedDiscData.testHom_id]
    exact Category.id_comp p
  have h₁ : IsSubtuple (testHom f.map) x (pointDisc z).tuple := ⟨Subtype.val_injective,
    fun p ↦ hz.imp fun i hi ↦ (h _).trans (hi.trans (Finset.mem_singleton.1 p.2).symm)⟩
  have h₂ : CommRingCat.ofHom ((functionsFunctor.map f).hom.comp c.symm.toAlgHom).toRingHom =
      h₁.discMap ≫ toPuncturedAt (pointDisc z).tuple (pointDisc z).puncturedLabels := by
    refine (congrArg (· ≫ PuncturedDiscData.functionsMap f) hc).trans ?_
    rw [Category.assoc, LanglandsTheory.toPuncturedAt_functionsMap f,
      h₁.discMap_comp (isSubtuple_of_covers hall) (PuncturedDiscData.isSubtuple f)
        (Category.comp_id _).symm, Category.assoc]
  have h₃ : (pointDiscIdeal x i).map (((openSeries hD hV hs).toAlgHom.comp
      (functionsFunctor.map f).hom).comp c.symm.toAlgHom).toRingHom =
        (((pointDiscIdeal x i).map h₁.discMap.hom).map (toPuncturedAt (pointDisc z).tuple
          (pointDisc z).puncturedLabels).hom).map (openSeries hD hV hs).toAlgHom.toRingHom :=
    (map_comp_comp_toRingHom _ _ _ _).trans (congrArg (Ideal.map _)
      ((congrArg (fun f ↦ Ideal.map (CommRingCat.Hom.hom f) _) h₂).trans (Ideal.map_map _ _).symm))
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · have hz : z ∈ (pointDisc z).points := Finset.mem_singleton_self z
    have h₄ : ((pointDiscIdeal x i).map h₁.discMap.hom).map (toPuncturedAt (pointDisc z).tuple
        (pointDisc z).puncturedLabels).hom = graphsFunctionsIdeal (pointDisc z) :=
      congrArg (Ideal.map _) ((h₁.map_pointDiscIdeal (j := ⟨z, hz⟩) ((h _).trans hi)).trans
        (pointDiscIdeal_eq_discKer_of_card (D := pointDisc z) (Finset.card_singleton z) ⟨z, hz⟩))
    rw [h₃, h₄, span_openCoordinate hD hV hs, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun a ↦ Ideal.span {a}) (openSeries_openCoordinate hD hV hs)
  · rw [h₃, h₁.map_pointDiscIdeal_eq_top, Ideal.map_top, Ideal.map_top]
    rw [h]
    rintro t ⟨q, hq⟩
    obtain rfl := (Finset.mem_singleton.1 hq).symm
    exact hi t PUnit.unit

omit hc in
/-- The restriction of functions to the punctured disc. -/
theorem openLaurent_algebraMap {c' : discFunctions (punctureAll D) ≃ₐ[k] puncturedRing x}
    (h : ∀ r, c' (discFunctionsMap (toPunctureAll D) r) =
      algebraMap (discRing x) (puncturedRing x) (c r))
    {f' : punctureAll D ⟶ punctureAll (pointDisc z)} (hf' : f'.map = 𝟙 _) (r : discRing x) :
    ((openLaurent hD hV hs).toAlgHom.comp (functionsFunctor.map f').hom).comp c'.symm.toAlgHom
        (algebraMap (discRing x) (puncturedRing x) r) = LaurentSeries.ofPowerSeriesAlgHom k _
      (((openSeries hD hV hs).toAlgHom.comp (functionsFunctor.map f).hom).comp c.symm.toAlgHom
        r) := by
  obtain ⟨r, rfl⟩ := c.surjective r
  change openLaurent hD hV hs ((functionsFunctor.map f').hom (c'.symm
    (algebraMap (discRing x) (puncturedRing x) (c r)))) = LaurentSeries.ofPowerSeriesAlgHom k _
      (openSeries hD hV hs ((functionsFunctor.map f).hom (c.symm (c r))))
  have h₁ : toPunctureAll D ≫ f' = f ≫ SatakeTheory.PointFibre.puncture (pointDisc z) :=
    PuncturedDiscData.Hom.ext ((congrArg (𝟙 _ ≫ ·) hf').trans (congrArg (· ≫ 𝟙 _) hf).symm)
  have h₂ := DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
    ((functionsFunctor.map_comp _ _).symm.trans
      ((congrArg functionsFunctor.map h₁).trans (functionsFunctor.map_comp _ _)))) r
  rw [← h r, c'.symm_apply_apply, c.symm_apply_apply]
  exact (congrArg (openLaurent hD hV hs) h₂).trans (openLaurent_puncture hD hV hs _)

end Curve

section Series

variable {A : CommAlgCat.{u} k} {J : Type u} [Fintype J] {z : J → (testScheme A ⟶ X)}
  (hz : AreApart z) {I : Type u} [Fintype I] {x : I → (testScheme A ⟶ X)} {l : I → J}
  (hx : ∀ i, x i = z (l i)) (hl : Function.Surjective l) {V : J → X.left.Opens}
  {s : ∀ c, Γ(X.left, V c)} (hV : ∀ c, IsAffineOpen (V c)) (hs : ∀ c, IsCoordinate X.hom (s c))
  (hD : ∀ c, IsDiscIn (V c) (pointDisc (z c)))

include hz in
/-- The functions on the disc around the points are power series at each of them, and those on the
punctured disc are Laurent series. -/
theorem exists_pointDiscs_series {t : Finset (testScheme A ⟶ X)} (ht : ∀ q, q ∈ t ↔ ∃ c, q = z c) :
    ∃ (f : ∀ c, (⟨A, t, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X) ⟶ pointDisc (z c))
      (f' : ∀ c, punctureAll (⟨A, t, ∅, Finset.empty_subset _⟩ : PuncturedDiscData X) ⟶
        punctureAll (pointDisc (z c))),
      (∀ c, (f c).map = 𝟙 A) ∧ (∀ c, (f' c).map = 𝟙 A) ∧
      (Function.Bijective fun r c ↦ (openSeries (hD c) (hV c) (hs c)).toAlgHom.comp
        (functionsFunctor.map (f c)).hom r) ∧
      Function.Bijective fun r c ↦ (openLaurent (hD c) (hV c) (hs c)).toAlgHom.comp
        (functionsFunctor.map (f' c)).hom r := by
  obtain ⟨f, f', hf, hf', hb, hb'⟩ := exists_pointDiscs hz ht
  exact ⟨f, f', hf, hf',
    (Equiv.piCongrRight fun c ↦ (openSeries (hD c) (hV c) (hs c)).toEquiv).bijective.comp hb,
    (Equiv.piCongrRight fun c ↦ (openLaurent (hD c) (hV c) (hs c)).toEquiv).bijective.comp hb'⟩

include hz hx hl

/-- **The functions on the disc around points apart with coordinates** are power series at each of
them, and those on the punctured disc are Laurent series. -/
theorem exists_discRing_series :
    ∃ (e : ∀ _, discRing x →ₐ[k] (A : Type u)⟦X⟧) (e' : ∀ _, puncturedRing x →ₐ[k] (A : Type u)⸨X⸩),
      (Function.Bijective fun r c ↦ e c r) ∧ (Function.Bijective fun r c ↦ e' c r) ∧
      (∀ c r, e' c (algebraMap (discRing x) (puncturedRing x) r) =
        LaurentSeries.ofPowerSeriesAlgHom k A (e c r)) ∧
      (∀ i, (pointDiscIdeal x i).map (e (l i)).toRingHom = Ideal.span {PowerSeries.X}) ∧
      (∀ i c, l i ≠ c → (pointDiscIdeal x i).map (e c).toRingHom = ⊤) ∧
      ∀ c, algHomEquivSpec (e c) ≫ discι x = seriesOn (hV c) (hs c) (hD c) ≫ pointDiscι (z c) := by
  obtain ⟨t, ht⟩ : ∃ t : Finset (testScheme A ⟶ X), ∀ q, q ∈ t ↔ ∃ c, q = z c := by
    classical exact ⟨Finset.univ.image z, fun q ↦ by simp [eq_comm]⟩
  obtain ⟨f, f', hf, hf', hb, hb'⟩ := exists_pointDiscs_series hz hV hs hD ht
  let D : PuncturedDiscData X := ⟨A, t, ∅, Finset.empty_subset _⟩
  have hmem (i : I) : x i ∈ D.points := (ht _).2 ⟨l i, hx i⟩
  have hz' (c : J) : ∃ i, x i = z c := (hl c).imp fun i hi ↦ (hx i).trans (congrArg z hi)
  have hall (p) (hp : p ∈ D.points) : ∃ i, x i = p := by
    obtain ⟨c, rfl⟩ := (ht p).1 hp
    exact hz' c
  obtain ⟨a, a', h, ha⟩ : ∃ (a : discFunctions D ≃ₐ[k] discRing x)
      (a' : discFunctions (punctureAll D) ≃ₐ[k] puncturedRing x),
      (∀ r, a' (discFunctionsMap (toPunctureAll D) r) =
        algebraMap (discRing x) (puncturedRing x) (a r)) ∧
      CommRingCat.ofHom a.symm.toAlgHom.toRingHom =
        (isSubtuple_of_covers hall).discMap ≫ toPuncturedAt D.tuple D.puncturedLabels := by
    obtain ⟨χ, χK, hχ, hχK, h, h'⟩ := exists_discFunctions_iso_of_covers (D := D) rfl hmem hall
    exact ⟨.ofBijective χ hχ, .ofBijective χK hχK, h, CommRingCat.hom_ext (RingHom.ext fun r ↦
      (AlgEquiv.ofBijective χ hχ).symm_apply_eq.2 (h' r).symm)⟩
  exact ⟨fun c ↦ ((openSeries (hD c) (hV c) (hs c)).toAlgHom.comp
      (functionsFunctor.map (f c)).hom).comp a.symm.toAlgHom,
    fun c ↦ ((openLaurent (hD c) (hV c) (hs c)).toAlgHom.comp
      (functionsFunctor.map (f' c)).hom).comp a'.symm.toAlgHom,
    bijective_pi_comp_symm hb a, bijective_pi_comp_symm hb' a',
    fun c ↦ openLaurent_algebraMap (D := D) (hf c) (hV c) (hs c) (hD c) h (hf' c),
    fun i ↦ (map_pointDiscIdeal_series hall ha (hf _) (hV _) (hs _) (hD _) (hz' _) i).1 (hx i),
    fun i c hi ↦ (map_pointDiscIdeal_series hall ha (hf _) (hV _) (hs _) (hD _) (hz' _) i).2
      (hx i ▸ hz (Ne.symm hi)),
    fun c ↦ algHomEquivSpec_series_comp_discι hall ha (hf c) (hV c) (hs c) (hD c)⟩

end Series

end SatakeTheory.MainEquivalence
