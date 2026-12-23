import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.Lemmas.DerivedGeometry.SmoothPoints.PointCharts
import Canon.Lemmas.LanglandsSpectral.ICN.CoveredLocus
import Canon.Lemmas.SatakeTheory.MainEquivalence.FiniteFamilies.Proofs.EmptyCharts
import Canon.Lemmas.SatakeTheory.MainEquivalence.FiniteFamilies.Proofs.ModelEdges

/-!
# Charts outside a finite family

A finite family of points of a quasi-smooth stack over an algebraically closed field is closed. So a
point that is not a member has a smooth chart without members, and the direct image of the structure
sheaf of the family vanishes there.

## Main results

* `SatakeTheory.MainEquivalence.IsPointModel.exists_isSmoothPoint_disjoint`: the chart.
* `SatakeTheory.MainEquivalence.IsPointModel.exists_isZero`: the direct image vanishes on it.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite DerivedGeometry DerivedGeometry.Prestack InfinityCat
  SSet
open SatakeTheory.CoarseFunctor (hoPull)

/-- A function vanishes on the image of a finite map and not at a point outside it. -/
theorem OpenOrbit.exists_apply_ne_zero {k A B : Type*} [Field k] [IsAlgClosed k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] {f : A →ₐ[k] B}
    (hf : f.toRingHom.Finite) (x : A →ₐ[k] k) (hx : ∀ z : B →ₐ[k] k, z.comp f ≠ x) :
    ∃ r, f r = 0 ∧ x r ≠ 0 := by
  by_contra! h
  let := f.toRingHom.toAlgebra
  have : Module.Finite A B := hf
  have : Algebra.FiniteType k B := RingHom.finiteType_algebraMap.1 (f.comp_algebraMap ▸
    hf.finiteType.comp (RingHom.finiteType_algebraMap.2 inferInstance))
  have := (OpenOrbit.ker_isMaximal x).isPrime
  obtain ⟨Q, -, hQ, hQx⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker x)
    (⊥ : Ideal B) fun a ha => h a ha
  obtain ⟨z, hz⟩ := exists_eq_comp_of_mem_range_comap (φ := f) x ⟨⟨Q, hQ⟩, PrimeSpectrum.ext hQx⟩
  exact hx z hz.symm

/-- A map to a point over an ordinary algebra comes from the point over `π₀`, up to equivalence. -/
theorem DerivedGeometry.exists_hom_eq_discretePoint {k : Type u} [CommRing k] {P : SSet.{u + 1}}
    {p : P ⟶ animatedAlgebras k} (hp : leftFibrations p) {y : P _⦋0⦌} {z z' : DiscretePoint p}
    (s : Edge y z.pt) (s' : Edge y z'.pt) (φ : z.R ⟶ z'.R)
    (h : pointMap (animatedAlgebras.piZero k) p s ≫ z.ringIso.hom ≫ φ =
      pointMap (animatedAlgebras.piZero k) p s' ≫ z'.ringIso.hom) :
    ∃ (v : P _⦋0⦌) (hv : p.app _ v = discreteVertex z'.R) (e : Edge z.pt v),
      DiscretePoint.hom (y := ⟨v, _, hv⟩) e = φ ∧ Nonempty (Edge v z'.pt) ∧
        Nonempty (Edge z'.pt v) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  obtain ⟨v, hv, e, -, he⟩ := DiscretePoint.exists_lift hp z φ
  let V : DiscretePoint p := ⟨v, _, hv⟩
  obtain ⟨c, ⟨t⟩⟩ := InfinityCat.exists_compStruct s e
  have hc : pointMap (animatedAlgebras.piZero k) p c ≫ V.ringIso.hom =
      pointMap (animatedAlgebras.piZero k) p s' ≫ z'.ringIso.hom := by
    have h₁ : pointMap (animatedAlgebras.piZero k) p s ≫ pointMap (animatedAlgebras.piZero k) p e =
      pointMap (animatedAlgebras.piZero k) p c := nerve.homEquiv_comp (t.map (p ≫ _))
    rw [← h, ← h₁, ← he, DiscretePoint.hom, Iso.hom_inv_id_assoc, Category.assoc]
  exact ⟨v, hv, e, he, LanglandsSpectral.nonempty_edge_discretePoint hp (z := V) c s' (𝟙 _)
    ((congrArg (_ ≫ ·) (Category.comp_id _)).trans hc),
    LanglandsSpectral.nonempty_edge_discretePoint hp (z' := V) s' c (𝟙 _)
      ((congrArg (_ ≫ ·) (Category.comp_id _)).trans hc.symm)⟩

namespace SatakeTheory.MainEquivalence

/-- A function that is not zero at a point over the ground field is invertible there. -/
private theorem isUnit_of_apply_ne_zero {k : Type u} [Field k] {R A B C : CommAlgCat.{u} k}
    {θ : R ⟶ A} {e : A ⟶ B} {κ : B ≅ C} (hC : C = .of k k) {r : R}
    (hr : ((θ ≫ e ≫ κ.hom) ≫ eqToHom hC).hom r ≠ 0) : IsUnit (e.hom (θ.hom r)) := by
  subst hC
  exact (isUnit_hom_iff κ _).1 (isUnit_iff_ne_zero.2 hr)

/-- The images of an invertible function are invertible. -/
private theorem isUnit_of_eq_comp {k : Type u} [Field k] {R A B C D E : CommAlgCat.{u} k}
    {θ : R ⟶ A} {m : A ⟶ B} {m' : B ⟶ C} {s : A ⟶ C} (hs : m ≫ m' = s) {κ : C ⟶ D} {l : R ⟶ D}
    (hl : l = θ ≫ s ≫ κ) {j : D ⟶ E} {g : R ⟶ E} (hg : g = l ≫ j) {r : R}
    (hr : IsUnit (m.hom (θ.hom r))) : IsUnit (g.hom r) := by
  subst hs hl hg
  exact ((hr.map m'.hom).map κ.hom).map j.hom

/-- Maps out of an object, seen from an isomorphic one. -/
private theorem comp_inv_comp {C : Type*} [Category* C] {A B D E : C} {θ : A ≅ B} {s : A ⟶ D}
    {i : D ⟶ B} (h : θ.hom = s ≫ i) (t : A ⟶ E) : s ≫ i ≫ θ.inv ≫ t = t := by
  rw [← Category.assoc, ← h, θ.hom_inv_id_assoc]

variable {k : Type u} [Field k] {Y : Prestack k} {T : Type (u + 1)} [Category.{u} T]
  {a : T ⥤ CommAlgCat.{u} k}
  {Φ : Over.mk (nerveMap a ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ Y.obj}

/-- Every point has a truncation in the model. -/
theorem IsPointModel.exists_edge_modelPoint (hΦ : IsPointModel Φ) (y : Y.points _⦋0⦌) :
    ∃ (W : T) (s : Edge y (modelPoint Φ W).pt)
      (i : pointRing (animatedAlgebras.piZero k) Y.proj y ≅ a.obj W),
      i.hom = pointMap (animatedAlgebras.piZero k) Y.proj s ≫ (modelPoint Φ W).ringIso.hom := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.2
  obtain ⟨w, hw, t, ht⟩ := exists_edge_discretePoint Y.2 y (𝟙 _)
  obtain ⟨W, i, hi⟩ := hΦ.exists_edge ⟨w, _, hw⟩
  obtain ⟨j, hj, -⟩ := exists_inverse_edge hi
  obtain ⟨s, ⟨hs⟩⟩ := InfinityCat.exists_compStruct t j
  have h₁ : pointMap (animatedAlgebras.piZero k) Y.proj t ≫ pointMap (animatedAlgebras.piZero k)
      Y.proj j = pointMap (animatedAlgebras.piZero k) Y.proj s :=
    nerve.homEquiv_comp (hs.map (Y.proj ≫ _))
  have h₂ : IsIso (pointMap (animatedAlgebras.piZero k) Y.proj j) :=
    isIso_edgeMap (Y.proj ≫ animatedAlgebras.piZero k) hj
  have h₃ : IsIso (pointMap (animatedAlgebras.piZero k) Y.proj t) :=
    (Iso.comp_hom_eq_id _).1 ht ▸ inferInstance
  have h₄ : IsIso (pointMap (animatedAlgebras.piZero k) Y.proj s) := h₁ ▸ inferInstance
  exact ⟨W, s, asIso (pointMap (animatedAlgebras.piZero k) Y.proj s) ≪≫ (modelPoint Φ W).ringIso,
    rfl⟩

/-- A map to the ground field, as a map to an equal algebra. -/
private theorem comp_ofHom_eqToHom {k : Type u} [Field k] {A B C : CommAlgCat.{u} k}
    (hC : C = .of k k) {f : A ⟶ B} {χ : B →ₐ[k] k} {φ : A ⟶ C}
    (h : χ.comp f.hom = (φ ≫ eqToHom hC).hom) :
    f ≫ CommAlgCat.ofHom χ ≫ eqToHom hC.symm = φ := by
  subst hC
  rw [eqToHom_refl, Category.comp_id] at h ⊢
  exact CommAlgCat.hom_ext h

/-- A function on a chart that vanishes on a family and not at a given point outside it. -/
private theorem exists_isUnit_of_isEmpty [IsAlgClosed k] {y : Y.points _⦋0⦌} {W : T}
    {s : Edge y (modelPoint Φ W).pt}
    {θ : pointRing (animatedAlgebras.piZero k) Y.proj y ≅ a.obj W}
    (hθ : θ.hom = pointMap (animatedAlgebras.piZero k) Y.proj s ≫ (modelPoint Φ W).ringIso.hom)
    (hW : Algebra.FiniteType k (a.obj W)) {U V : T} (i : U ⟶ V) {f : W ⟶ V}
    (hf : (a.map f).hom.toRingHom.Finite) {x : DiscretePoint Y.proj} (hx : x.R = .of k k)
    (h : IsEmpty (Edge (modelPoint Φ U).pt x.pt)) (e : Edge y x.pt) :
    ∃ r, (a.map f).hom r = 0 ∧
      IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj e).hom (θ.inv.hom r)) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.2
  obtain ⟨v, hv, l, hl, ⟨l'⟩, -⟩ := exists_hom_eq_discretePoint Y.2 (z := modelPoint Φ W) s e _
    (comp_inv_comp hθ _)
  obtain ⟨r, hr, hrx⟩ := OpenOrbit.exists_apply_ne_zero hf
    ((θ.inv ≫ pointMap (animatedAlgebras.piZero k) Y.proj e ≫ x.ringIso.hom) ≫ eqToHom hx).hom
    fun χ hχ => by
      obtain ⟨x', hx', m, -, hm⟩ := DiscretePoint.exists_lift Y.2 (modelPoint Φ V)
        (CommAlgCat.ofHom χ ≫ eqToHom hx.symm)
      obtain ⟨n, hn⟩ := DiscretePoint.exists_comp Y.2 (z := ⟨x', _, hx'⟩) (modelEdge Φ f) m
      obtain ⟨q, -⟩ := DiscretePoint.exists_factor Y.2 (y := ⟨x', _, hx'⟩) (z := ⟨v, _, hv⟩) n l
        (φ := 𝟙 _) (by
          rw [hn, hm, hom_modelEdge, hl]
          exact (Category.comp_id _).trans (comp_ofHom_eqToHom hx hχ))
      obtain ⟨m', -⟩ := InfinityCat.exists_compStruct (modelEdge Φ i) m
      obtain ⟨q', -⟩ := InfinityCat.exists_compStruct m' q
      obtain ⟨q'', -⟩ := InfinityCat.exists_compStruct q' l'
      exact h.false q''
  exact ⟨r, hr, isUnit_of_apply_ne_zero hx hrx⟩

/-- A point of a family at which a function is invertible that vanishes on the family is empty. -/
private theorem subsingleton_of_isUnit (hΦ : IsPointModel Φ) {y : Y.points _⦋0⦌} {W : T}
    {s : Edge y (modelPoint Φ W).pt}
    {θ : pointRing (animatedAlgebras.piZero k) Y.proj y ≅ a.obj W}
    (hθ : θ.hom = pointMap (animatedAlgebras.piZero k) Y.proj s ≫ (modelPoint Φ W).ringIso.hom)
    {U D : T} {f : W ⟶ D} (hf : ∀ {V : T} (_ : U ⟶ V) (g : W ⟶ V), ∃ d, f ≫ d = g) {r : a.obj W}
    (hr : (a.map f).hom r = 0) {y' : Y.points _⦋0⦌} {m : Edge y y'}
    (hm : IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj m).hom (θ.inv.hom r)))
    {z : DiscretePoint Y.proj} (m' : Edge y' z.pt) (n : Edge (modelPoint Φ U).pt z.pt) :
    Subsingleton z.R := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.2
  obtain ⟨s', ⟨hs'⟩⟩ := InfinityCat.exists_compStruct m m'
  obtain ⟨v', hv', l₂, hl₂, -, ⟨b⟩⟩ := exists_hom_eq_discretePoint Y.2 (z := modelPoint Φ W)
    s s' _ (comp_inv_comp hθ _)
  let V' : DiscretePoint Y.proj := ⟨v', _, hv'⟩
  obtain ⟨V, i', hi'⟩ := hΦ.exists_edge V'
  obtain ⟨j', -, -⟩ := exists_inverse_edge hi'
  obtain ⟨n₁, -⟩ := InfinityCat.exists_compStruct n b
  obtain ⟨n₂, -⟩ := InfinityCat.exists_compStruct n₁ j'
  obtain ⟨n₃, hn₃⟩ := DiscretePoint.exists_comp Y.2 (y := V') l₂ j'
  obtain ⟨g₁, -⟩ := hΦ.exists_map_eq_hom n₂
  obtain ⟨g₂, hg₂⟩ := hΦ.exists_map_eq_hom n₃
  have h₁ : IsUnit ((a.map g₂).hom r) := isUnit_of_eq_comp
    (nerve.homEquiv_comp (hs'.map (Y.proj ≫ animatedAlgebras.piZero k))) hl₂ (hg₂.trans hn₃) hm
  obtain ⟨d, rfl⟩ := hf g₁ g₂
  have h₂ : (a.map (f ≫ d)).hom r = 0 := by
    rw [a.map_comp, CommAlgCat.hom_comp, AlgHom.comp_apply, hr, map_zero]
  have : Subsingleton (modelPoint Φ V).R :=
    subsingleton_of_zero_eq_one (isUnit_zero_iff.1 (h₂ ▸ h₁))
  exact (DiscretePoint.hom (y := V') i').hom.toRingHom.codomain_trivial

variable [CharZero k] [IsAlgClosed k]

/-- **A point outside a finite family has a chart that does not meet it.** -/
theorem IsPointModel.exists_isSmoothPoint_disjoint (hΦ : IsPointModel Φ) (hY : IsArtinStack Y)
    (hl : IsLocallyAlmostOfFiniteType Y) {U : T} (hU : ∀ w, Algebra.FiniteType k (a.obj w) →
      ∃ c : BinaryCofan U w, Nonempty (IsColimit c) ∧ (a.map c.inr).hom.toRingHom.Finite)
    {x : DiscretePoint Y.proj} (hx : x.R = .of k k) (h : IsEmpty (Edge (modelPoint Φ U).pt x.pt)) :
    ∃ y, IsSmoothPoint Y y ∧ Nonempty (Edge y x.pt) ∧ ∀ z : DiscretePoint Y.proj,
      Nonempty (Edge y z.pt) → Nonempty (Edge (modelPoint Φ U).pt z.pt) → Subsingleton z.R := by
  obtain ⟨y, hy, ⟨e⟩⟩ := exists_isSmoothPoint_edge hY hx
  obtain ⟨W, s, θ, hθ⟩ := hΦ.exists_edge_modelPoint y
  have hW : Algebra.FiniteType k (a.obj W) :=
    (finiteType_pointRing_of_isSmoothPoint (hl.2 0) hy).equiv (CommAlgCat.algEquivOfIso θ)
  obtain ⟨c, ⟨hc⟩, hcf⟩ := hU W hW
  obtain ⟨r, hr, hrx⟩ := exists_isUnit_of_isEmpty hθ hW c.inl hcf hx h e
  obtain ⟨y', m, hy', hm, hm'⟩ := exists_isSmoothPoint_isUnit (isEquivalence_toAnimated k) hy
    (θ.inv.hom r)
  exact ⟨y', hy', hm' _ e hrx, fun z ⟨m'⟩ ⟨n⟩ => subsingleton_of_isUnit hΦ hθ
    (fun g₁ g₂ => ⟨hc.desc (BinaryCofan.mk g₁ g₂), hc.fac _ ⟨.right⟩⟩) hr hm m' n⟩

/-- **The direct image of a finite family vanishes on a chart** at a point outside it. -/
theorem IsPointModel.exists_isZero (hΦ : IsPointModel Φ) (hY : IsArtinStack Y)
    (hl : IsLocallyAlmostOfFiniteType Y) {U : T} {F : AffineFamily Y (a.obj U)}
    (hF : ∃ e : Edge ((Prestack.Hom.points F.map).app _ F.point) (modelPoint Φ U).pt,
      IsInvertibleEdge e)
    (hU : ∀ w, Algebra.FiniteType k (a.obj w) →
      ∃ c : BinaryCofan U w, Nonempty (IsColimit c) ∧ (a.map c.inr).hom.toRingHom.Finite)
    {x : DiscretePoint Y.proj} (hx : x.R = .of k k) (h : IsEmpty (Edge (modelPoint Φ U).pt x.pt)) :
    ∃ y, IsSmoothPoint Y y ∧ Nonempty (Edge y x.pt) ∧
      IsZero ((hoPull (pointSlice.toBase _ y)).obj F.image) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.2
  obtain ⟨y, hy, hyx, hz⟩ := hΦ.exists_isSmoothPoint_disjoint hY hl hU hx h
  obtain ⟨e, he⟩ := hF
  obtain ⟨e', -, -⟩ := exists_inverse_edge he
  refine ⟨y, hy, hyx, F.isZero_hoPull_image hY.2.1 fun z hyz ⟨n⟩ => hz z hyz ?_⟩
  obtain ⟨n', -⟩ := InfinityCat.exists_compStruct e' n
  exact ⟨n'⟩

end SatakeTheory.MainEquivalence
