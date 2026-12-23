import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.IsoTransport
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.PullbackConnection
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Connection.ConnectionUniversal
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.FormalSection.Displacement
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Rigidified.TransportOfConnection

/-!
# The transport of a connection section restricted to a curve

Let `f : X ⟶ A` be a map of a smooth curve and `P` a torsor on `X × V` with a map to `E` over
`f × V`.  The connection on `P` given by the connection on the line pulled back along `f` carries
points along the first neighbourhood of the diagonal of `X` as the formal section of derivatives
carries their images in `E`.

See more: Laumon, *Transformation de Fourier généralisée*, §2.

## Main results

* `AlgebraicGeometry.SchemeTorsor.IsTransportConnection.lineValue_comp`: the values of a point
  moved by the transport of a connection on the line.
* `LanglandsSpectral.IsConnectionSection.transportPoint_pointAlong`: the restriction.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open DerivedGeometry DeRhamCrystal AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry
  AlgebraicGeometry.Scheme.diagonalNeighbourhood
open ClassicalLanglands hiding associatedBundle
open SatakeTheory.RankOne.ClassicalLanglands
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj DualNumber TensorProduct

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

open _root_.AlgebraicGeometry.SchemeTorsor

section

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {X S T : Over B} [IsSeparated X.hom]
  {P : SchemeTorsor G (X ⊗ S)}

/-- A point over the first projection and its transport. -/
theorem exists_lift_pointAlong (c : P.ConnectionAlongFst) (z : T ⟶ firstOver X ⊗ S)
    (p : T ⟶ P.tot) (hp : p ≫ P.proj = z ≫ firstSnd X ▷ S) :
    ∃ r : T ⟶ (P.pullback (firstFst X ▷ S)).tot,
      r ≫ P.pullbackFst (firstFst X ▷ S) = pointAlong c.iso z p hp ∧
        r ≫ c.transport.hom = p := by
  refine ⟨(P.isPullback_pullbackFst (firstSnd X ▷ S)).lift p z hp ≫ c.iso.hom.hom,
    Category.assoc _ _ _, ?_⟩
  have e : c.iso.hom.hom ≫ c.iso.inv.hom = 𝟙 _ := by
    rw [← comp_hom, c.iso.hom_inv_id, id_hom]
  rw [transport_hom_eq, Category.assoc, reassoc_of% e, IsPullback.lift_fst]

end

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X S Z : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] {P : SchemeTorsor (multiplicativeGroup k) (X ⊗ S)}
  {C : ConnectionAlong (SemiCartesianMonoidalCategory.fst X S)
     (SemiCartesianMonoidalCategory.snd X S) P.characterLine}
  {τ : MapOver (firstSnd X ▷ S) (P.pullback (firstFst X ▷ S)) P}

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
-- morphisms into a product are slow to unify
/-- **The values of a point moved by the transport of a connection on the line**: those of the
point plus the form of the chart times those of the derivative. -/
theorem IsTransportConnection.lineValue_comp (hτ : IsTransportConnection C τ) {U : X.left.Opens}
    (hU : IsAffineOpen U) (c : CoordinateSystem k Γ(X.left, U) (Fin 1))
    {W : (X ⊗ S).left.Opens} (hW : W ≤ (SemiCartesianMonoidalCategory.fst X S).left ⁻¹ᵁ U)
    (r : Z ⟶ (P.pullback (firstFst X ▷ S)).tot)
    (hr : (⊤ : Z.left.Opens) ≤
      (r ≫ (P.pullback (firstFst X ▷ S)).proj).left ⁻¹ᵁ ((firstFst X ▷ S).left ⁻¹ᵁ W))
    (h₁ : (⊤ : Z.left.Opens) ≤ ((r ≫ P.pullbackFst (firstFst X ▷ S)) ≫ P.proj).left ⁻¹ᵁ W)
    (h₂ : (⊤ : Z.left.Opens) ≤ ((r ≫ τ.hom) ≫ P.proj).left ⁻¹ᵁ W)
    (s : Γ(P.characterLine, W)) :
    lineValue (r ≫ τ.hom) h₂ s = lineValue (r ≫ P.pullbackFst (firstFst X ▷ S)) h₁ s +
      ClassicalLanglands.pullSection (r ≫ (P.pullback (firstFst X ▷ S)).proj) hr (chartForm c hW) *
        lineValue (r ≫ P.pullbackFst (firstFst X ▷ S)) h₁
          (C.act hW (coordinateField hU c le_rfl 0) s) := by
  rw [← lineValue_pullLine τ r (preimage_firstSnd_whisker W) hr h₂ s]
  change lineValue r hr (movedSection τ s) = _
  rw [hτ U hU c W hW s, connectionSection, map_add, lineValue_smul]
  exact congrArg₂ (fun x y => x + _ * y)
    (lineValue_pullLine (MapOver.ofPullback P (firstFst X ▷ S)) r le_rfl hr h₁ s)
    (lineValue_pullLine (MapOver.ofPullback P (firstFst X ▷ S)) r le_rfl hr h₁ _)

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

namespace SatakeTheory.RankOne.LanglandsSpectral

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

open _root_.AlgebraicGeometry.SchemeTorsor (lineValue)
open SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor (IsTransportConnection)
open _root_.AlgebraicGeometry.Scheme.Modules (IsGenerator)

variable {k : Type u} [Field k]

/-- The functions pulled back by a point of an affine chart. -/
theorem appLE_eq_of_affineChart {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}
    (hU : IsAffineOpen U) {T : Type u} [CommRing T] [Algebra k T] (φ : Γ(X.left, U) →ₐ[k] T)
    (x : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X)
    (hx : algHomEquivSpec φ ≫ affineChart hU = x)
    (h : (⊤ : ((Spec (.of T)).asOver (Spec (.of k))).left.Opens) ≤ x.left ⁻¹ᵁ U)
    (b : Γ(X.left, U)) :
    ClassicalLanglands.pullSection x h b = (Scheme.ΓSpecIso (CommRingCat.of T)).inv (φ b) := by
  subst hx
  change ((Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hU.fromSpec).appLE U ⊤ h) b = _
  refine (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE _ hU.fromSpec U ⊤ ⊤
    hU.fromSpec_preimage_self.ge le_top).symm b).trans ?_
  have e : hU.fromSpec.appLE U ⊤ hU.fromSpec_preimage_self.ge =
      (Scheme.ΓSpecIso Γ(X.left, U)).inv := by
    simp only [Scheme.Hom.appLE, IsAffineOpen.fromSpec_app_self, Category.assoc,
      ← Functor.map_comp]
    exact (congrArg (_ ≫ ·) ((Spec Γ(X.left, U)).presheaf.map_id (op ⊤))).trans
      (Category.comp_id _)
  rw [ConcreteCategory.comp_apply, e]
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom φ.toRingHom)) b).symm

/-- An element as a function on the whole spectrum. -/
theorem specCoefficient_top {T : Type u} [CommRing T] [Algebra k T] (x : T) :
    specCoefficient (k := k) (T := T) ⊤ x = (Scheme.ΓSpecIso (CommRingCat.of T)).inv x :=
  ConcreteCategory.congr_hom
    (((Spec (.of T)).asOver (Spec (.of k))).left.presheaf.map_id (op ⊤)) _

variable [CharZero k] [IsAlgClosed k] {A V X : Over (Spec (CommRingCat.of k))} [GrpObj A]
  [IsAbelianVariety A] [IsCommMonObj A] [IsSeparated X.hom]
  {B₀ : Type u} [CommRing B₀] [Algebra k B₀] [Algebra B₀ k] [IsScalarTower k B₀ k] {n : ℕ}
  {bs : Module.Basis (Fin n) k (k ⊗[B₀] Ω[B₀⁄k])}
  {j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ A} [IsOpenImmersion j₀.left]
  {h₀ : chartPoint k B₀ j₀ = 1} {χ₀ : UnitChart A B₀} {G₀ : TangentFrame χ₀ n}
  (hG₀ : ∀ i, algHomEquivSpec (G₀.tangent i) ≫ χ₀.map = ((cotangentFrame bs j₀ h₀).tangent i).1)
  {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)} {e₀ : V ⟶ E.tot}
  (he₀ : e₀ ≫ E.proj = CartesianMonoidalCategory.lift 1 (𝟙 V)) {Φ : E.Addition e₀}
  {C : ConnectionAlong (SemiCartesianMonoidalCategory.fst A V)
     (SemiCartesianMonoidalCategory.snd A V) E.characterLine} {S : Φ.FormalSection}
  (hS : IsConnectionSection (F := cotangentFrame bs j₀ h₀) G₀
    (FrameDerivative.ofConnection C) S)
  {f : X ⟶ A} {P : SchemeTorsor (multiplicativeGroup k) (X ⊗ V)}
  {m : SchemeTorsor.MapOver (f ▷ V) P E}
  {C' : ConnectionAlong (SemiCartesianMonoidalCategory.fst X V)
     (SemiCartesianMonoidalCategory.snd X V) P.characterLine}
  (hC : IsPullbackConnection bs j₀ h₀ f
    (SchemeTorsor.bundleComparison m (FDComod.character k (1 : ℤ))) C C')
  {τ : SchemeTorsor.MapOver (firstSnd X ▷ V) (P.pullback (firstFst X ▷ V)) P}
  (hτ : IsTransportConnection C' τ)

-- morphisms into a product are slow to unify

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 100000 in
-- morphisms into a product are slow to unify
include hG₀ he₀ hS hC hτ in
/-- The restriction over a chart of the curve on which the line of `E` has a generator. -/
theorem IsConnectionSection.transportPoint_comp_of_chart {U₀ : X.left.Opens}
    (hU₀ : IsAffineOpen U₀) (c : CoordinateSystem k Γ(X.left, U₀) (Fin 1)) {W₀ : A.left.Opens}
    (hW₀ : IsAffineOpen W₀) (hf : U₀ ≤ f.left ⁻¹ᵁ W₀) {O : (A ⊗ V).left.Opens}
    {s : Γ(E.characterLine, O)} (hs : IsGenerator E.characterLine s) {T : Type u} [CommRing T]
    [Algebra k T] (r : (Spec (.of T)).asOver (Spec (.of k)) ⟶ (P.pullback (firstFst X ▷ V)).tot)
    (hr : (⊤ : ((Spec (.of T)).asOver (Spec (.of k))).left.Opens) ≤
      (r ≫ (P.pullback (firstFst X ▷ V)).proj).left ⁻¹ᵁ
        ((firstFst X ▷ V).left ⁻¹ᵁ ((SemiCartesianMonoidalCategory.fst X V).left ⁻¹ᵁ U₀ ⊓
          (f ▷ V).left ⁻¹ᵁ O)))
    (b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A ⊗ V)
    (hb : b = ((r ≫ τ.hom) ≫ m.hom) ≫ E.proj)
    (h : IsCloseFst T (((r ≫ P.pullbackFst (firstFst X ▷ V)) ≫ m.hom) ≫ E.proj) b) :
    S.transportPoint ((r ≫ P.pullbackFst (firstFst X ▷ V)) ≫ m.hom) b h =
      (r ≫ τ.hom) ≫ m.hom := by
  let Z := (Spec (.of T)).asOver (Spec (.of k))
  let W : (X ⊗ V).left.Opens := (SemiCartesianMonoidalCategory.fst X V).left ⁻¹ᵁ U₀ ⊓ (f ▷ V).left
    ⁻¹ᵁ O
  have hW : W ≤ (SemiCartesianMonoidalCategory.fst X V).left ⁻¹ᵁ U₀ := inf_le_left
  have hWO : W ≤ (f ▷ V).left ⁻¹ᵁ O := inf_le_right
  let z := r ≫ (P.pullback (firstFst X ▷ V)).proj
  let q := r ≫ P.pullbackFst (firstFst X ▷ V)
  let p := r ≫ τ.hom
  have hqz : q ≫ P.proj = z ≫ firstFst X ▷ V := by
    simp only [q, z, Category.assoc, SchemeTorsor.pullbackFst_proj]
  have hpz : p ≫ P.proj = z ≫ firstSnd X ▷ V := by
    simp only [p, z, Category.assoc, τ.isPullback.w]
  have hqm : (q ≫ m.hom) ≫ E.proj = (z ≫ firstFst X ▷ V) ≫ f ▷ V := by
    rw [SchemeTorsor.comp_mapOver_proj, hqz]
  have hpm : b = (z ≫ firstSnd X ▷ V) ≫ f ▷ V := by
    rw [hb]
    exact (SchemeTorsor.comp_mapOver_proj m p).trans (congrArg (· ≫ f ▷ V) hpz)
  have hz₁ : (⊤ : Z.left.Opens) ≤ (z ≫ firstFst X ▷ V).left ⁻¹ᵁ W := hr
  have hz₂ : (⊤ : Z.left.Opens) ≤ (z ≫ firstSnd X ▷ V).left ⁻¹ᵁ W :=
    hr.trans (z.left.preimage_mono (preimage_firstSnd_whisker W))
  have hq₁ : (⊤ : Z.left.Opens) ≤ (q ≫ P.proj).left ⁻¹ᵁ W := by rw [hqz]; exact hz₁
  have hp₂ : (⊤ : Z.left.Opens) ≤ (p ≫ P.proj).left ⁻¹ᵁ W := by rw [hpz]; exact hz₂
  have hq : (⊤ : Z.left.Opens) ≤ ((q ≫ m.hom) ≫ E.proj).left ⁻¹ᵁ O := by
    rw [hqm]; exact fun x hx => hWO (hz₁ hx)
  have hbO : (⊤ : Z.left.Opens) ≤ b.left ⁻¹ᵁ O := by
    rw [hpm]; exact fun x hx => hWO (hz₂ hx)
  have hfac : ∀ (w : Z ⟶ X ⊗ V), (⊤ : Z.left.Opens) ≤ w.left ⁻¹ᵁ W →
      ∃ φ : Γ(X.left, U₀) →ₐ[k] T, algHomEquivSpec φ ≫ affineChart hU₀ = w ≫
        SemiCartesianMonoidalCategory.fst X V :=
    fun w hw => by
      obtain ⟨φ, hφ⟩ := exists_affineChart_factor hU₀ (A := CommAlgCat.of k T) (w ≫
        SemiCartesianMonoidalCategory.fst X V)
        fun x => hW (hw (Set.mem_univ x))
      exact ⟨φ.hom, hφ⟩
  obtain ⟨φ, hφ⟩ := hfac _ hz₁
  obtain ⟨φ', hφ'⟩ := hfac _ hz₂
  obtain ⟨D, hD, hprop⟩ := exists_chartDerivative V hU₀ c
  obtain ⟨hsq, -, -, hsub⟩ := hprop W hW
  let e := Scheme.ΓSpecIso (CommRingCat.of T)
  let g : T := e.hom (ClassicalLanglands.pullSection z hr (chartForm c hW))
  have hg : e.inv g = ClassicalLanglands.pullSection z hr (chartForm c hW) :=
    Iso.hom_inv_id_apply e _
  let θ := coordinateField hU₀ c le_rfl 0
  have hφ₁ : ∀ a, ClassicalLanglands.pullSection z hr
      (ClassicalLanglands.pullSection (firstFst X ▷ V) le_rfl
        (ClassicalLanglands.pullSection (SemiCartesianMonoidalCategory.fst X V) hW a)) =
        e.inv (φ a) := fun a => by
    rw [pullSection_comp z (firstFst X ▷ V) rfl le_rfl hr hz₁,
      pullSection_comp (z ≫ firstFst X ▷ V) (SemiCartesianMonoidalCategory.fst X V) rfl hW hz₁ fun x
        hx => hW (hz₁ hx)]
    exact appLE_eq_of_affineChart hU₀ φ _ hφ _ a
  have hφ₂ : ∀ a, ClassicalLanglands.pullSection z hr
      (ClassicalLanglands.pullSection (firstSnd X ▷ V) (preimage_firstSnd_whisker W)
        (ClassicalLanglands.pullSection (SemiCartesianMonoidalCategory.fst X V) hW a)) =
        e.inv (φ' a) := fun a => by
    rw [pullSection_comp z (firstSnd X ▷ V) rfl (preimage_firstSnd_whisker W) hr hz₂,
      pullSection_comp (z ≫ firstSnd X ▷ V) (SemiCartesianMonoidalCategory.fst X V) rfl hW hz₂ fun x
        hx => hW (hz₂ hx)]
    exact appLE_eq_of_affineChart hU₀ φ' _ hφ' _ a
  have hinj : Function.Injective e.inv := (ConcreteCategory.bijective_of_isIso e.inv).1
  have hgg : g * g = 0 := hinj (by
    rw [map_mul, hg, map_zero]
    exact (map_mul (ClassicalLanglands.pullSection z hr) _ _).symm.trans (by rw [hsq, map_zero]))
  have hdis : ∀ a, φ' a = φ a + g * φ (θ.1.1 ⟨U₀, le_rfl⟩ a) := fun a => hinj (by
    let α := ClassicalLanglands.pullSection z hr
    rw [map_add, map_mul, hg, ← hφ₁, ← hφ₁, ← hφ₂]
    refine (congrArg α ?_).trans ((map_add α _ _).trans
      (congrArg (_ + ·) ((map_mul α _ _).trans (mul_comm _ _))))
    rw [← hD.apply_fst le_rfl hW a, ← hsub, add_sub_cancel])
  let π := pullSectionAlgHom f hf
  have hchart : affineChart hU₀ ≫ f = algHomEquivSpec π ≫ affineChart hW₀ :=
    affineChart_comp_eq f hW₀ hU₀ hf
  let coeff := frameCoeff bs j₀ h₀ f θ
  have hfst : ∀ (w : Z ⟶ X ⊗ V) (φ : Γ(X.left, U₀) →ₐ[k] T),
      algHomEquivSpec φ ≫ affineChart hU₀ = w ≫ SemiCartesianMonoidalCategory.fst X V →
      (w ≫ f ▷ V) ≫ SemiCartesianMonoidalCategory.fst A V = algHomEquivSpec (φ.comp π) ≫
      affineChart hW₀ := fun w φ hw => by
    rw [algHomEquivSpec_comp, Category.assoc, whiskerRight_fst, ← Category.assoc, ← hw,
      Category.assoc, hchart, Category.assoc]
  obtain ⟨h', hval⟩ := hS.lineValue_transportPoint_displacement (F := cotangentFrame bs j₀ h₀)
    hG₀ he₀ hW₀ (φ.comp π) (φ'.comp π) (fun l => g * φ (coeff l))
    (fun i l => by rw [mul_mul_mul_comm, hgg, zero_mul]) (fun a => by
      have ea := isFrameDifferential_frameCoeff bs j₀ h₀ f θ W₀ U₀ le_rfl hf a
      simp only [AlgHom.comp_apply, hdis]
      rw [show θ.1.1 ⟨U₀, le_rfl⟩ (π a) = _ from ea, map_sum, Finset.mul_sum]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun l _ => ?_)
      rw [restrictSections_self, map_mul, mul_assoc]
      rfl)
    (q ≫ m.hom) (by rw [← Category.assoc, hqm]; exact hfst _ φ hφ) b
    (by rw [hpm]; exact hfst _ φ' hφ')
    (by rw [← Category.assoc, hqm]; exact h.2.symm.trans (by rw [hqm]))
  refine (S.transportPoint_congr rfl rfl h h').trans ?_
  obtain ⟨u, -, huniq⟩ := SchemeTorsor.existsUnique_point_of_isUnit (E.isUnit_lineFun hs) b hbO
    (SchemeTorsor.isUnit_lineValue E hs (p ≫ m.hom) (W := ⊤) (hb ▸ hbO)).unit
  refine (huniq _ ⟨S.transportPoint_proj _ _ h', fun hO => ?_⟩).trans
    (huniq _ ⟨hb.symm, fun hO => rfl⟩).symm
  rw [hval hq hO s]
  symm
  change lineValue (p ≫ m.hom) (W := ⊤) _ s = _
  rw [← SchemeTorsor.lineValue_pullLine m p hWO hp₂ (hb ▸ hbO) s,
    hτ.lineValue_comp hU₀ c hW r hr hq₁ hp₂,
    SchemeTorsor.lineValue_pullLine m q hWO hq₁ hq s,
    show C'.act hW θ (SchemeTorsor.pullLine m hWO s) = ∑ l, _ from hC hW hWO θ s,
    map_sum, Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun l _ => ?_)
  rw [SchemeTorsor.lineValue_smul, specCoefficient_top, map_mul, hg, mul_assoc]
  refine congrArg (_ * ·) (congrArg₂ (· * ·) ?_
    (SchemeTorsor.lineValue_pullLine m q hWO hq₁ hq _))
  rw [← hφ₁, pullSection_comp z (firstFst X ▷ V) rfl le_rfl hr hz₁]
  exact (show ∀ (u v : Z ⟶ X ⊗ V), u = v → ∀ h₁ h₂ a, ClassicalLanglands.pullSection u
    (U := W) (V := ⊤) h₁ a = ClassicalLanglands.pullSection v h₂ a from by
      rintro u _ rfl _ _ _; rfl) _ _ hqz _ _ _

variable [SmoothOfRelativeDimension 1 X.hom] [Smooth X.hom]

-- morphisms into a product are slow to unify

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
include hG₀ he₀ hS hC hτ in
/-- **The formal section moves as the pulled back connection does.** -/
theorem IsConnectionSection.transportPoint_comp {T : Type u} [CommRing T] [Algebra k T]
    (r : (Spec (.of T)).asOver (Spec (.of k)) ⟶ (P.pullback (firstFst X ▷ V)).tot)
    (b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A ⊗ V)
    (hb : b = ((r ≫ τ.hom) ≫ m.hom) ≫ E.proj)
    (h : IsCloseFst T (((r ≫ P.pullbackFst (firstFst X ▷ V)) ≫ m.hom) ≫ E.proj) b) :
    S.transportPoint ((r ≫ P.pullbackFst (firstFst X ▷ V)) ≫ m.hom) b h =
      (r ≫ τ.hom) ≫ m.hom := by
  obtain ⟨O, s, -, hO, hs⟩ := E.exists_generators
  refine hom_ext_away fun x => ?_
  let w := (r ≫ (P.pullback (firstFst X ▷ V)).proj) ≫ firstFst X ▷ V
  let y := w.left x
  obtain ⟨W₀, hW₀, hyW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (TopologicalSpace.Opens.mem_top ((f.left ((SemiCartesianMonoidalCategory.fst X V).left y))))
  obtain ⟨U₀, hU₀W, hyU, hU₀, ⟨c⟩⟩ := exists_coordinateChart_of_relativeDimension X 1
    (U := f.left ⁻¹ᵁ W₀) hyW
  let o := (f ▷ V).left y
  let W : (X ⊗ V).left.Opens := (SemiCartesianMonoidalCategory.fst X V).left ⁻¹ᵁ U₀ ⊓ (f ▷ V).left
    ⁻¹ᵁ O o
  have hxW : x ∈ w.left ⁻¹ᵁ W := ⟨hyU, hO o⟩
  obtain ⟨_, ⟨t, rfl⟩, hxt, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show x ∈ w.left ⁻¹' (W : Set (X ⊗ V).left) from hxW) (W.isOpen.preimage w.left.continuous)
  refine ⟨t, hxt, ?_⟩
  let ρ := algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away t))
  have hρ : ∀ z', ρ.left z' ∈ w.left ⁻¹ᵁ W := fun z' => hsub
    ((PrimeSpectrum.localization_away_comap_range (Localization.Away t) t).le ⟨z', rfl⟩)
  rw [S.comp_transportPoint _ _ _ h (by simpa only [Category.assoc] using h.comp _)]
  refine (S.transportPoint_congr (by simp only [ρ, Category.assoc]) rfl _
    (by simpa only [Category.assoc] using h.comp _)).trans
    ((hS.transportPoint_comp_of_chart hG₀ he₀ hC hτ hU₀ c hW₀ hU₀W (hs o) (ρ ≫ r)
      (fun z' _ => hρ z') (ρ ≫ b) (by rw [hb]; simp only [Category.assoc]) _).trans
        (by simp only [ρ, Category.assoc]))

include hG₀ he₀ hS hC in
/-- **The restriction of a connection section to a curve**: pushing forward the point carried
along the connection on the pulled back torsor is transporting the image. -/
theorem IsConnectionSection.transportPoint_pointAlong {c : P.ConnectionAlongFst}
    (hc : IsTransportConnection C' c.transport) {T : Type u} [CommRing T] [Algebra k T]
    (z : (Spec (.of T)).asOver (Spec (.of k)) ⟶ firstOver X ⊗ V)
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) (hp : p ≫ P.proj = z ≫ firstSnd X ▷ V)
    (h : IsCloseFst T ((p ≫ m.hom) ≫ E.proj) (z ≫ firstFst X ▷ V ≫ f ▷ V)) :
    SchemeTorsor.pointAlong c.iso z p hp ≫ m.hom =
      S.transportPoint (p ≫ m.hom) (z ≫ firstFst X ▷ V ≫ f ▷ V) h := by
  obtain ⟨r, hqr, hr⟩ := SchemeTorsor.exists_lift_pointAlong c z p hp
  let q := SchemeTorsor.pointAlong c.iso z p hp
  have hq : (q ≫ m.hom) ≫ E.proj = z ≫ firstFst X ▷ V ≫ f ▷ V := by
    rw [SchemeTorsor.comp_mapOver_proj, SchemeTorsor.pointAlong_proj, Category.assoc]
  have h₁ : IsCloseFst T ((q ≫ m.hom) ≫ E.proj) ((p ≫ m.hom) ≫ E.proj) := by
    rw [hq]; exact h.symm
  have e₁ : S.transportPoint (q ≫ m.hom) ((p ≫ m.hom) ≫ E.proj) h₁ = p ≫ m.hom := by
    refine (S.transportPoint_congr (by rw [hqr]) rfl h₁ (by rw [hqr]; exact h₁)).trans
      ((hS.transportPoint_comp hG₀ he₀ hC hc r ((p ≫ m.hom) ≫ E.proj) (by rw [hr]) _).trans
        (by rw [hr]))
  have h₂ : IsCloseFst T
      (S.transportPoint (q ≫ m.hom) ((p ≫ m.hom) ≫ E.proj) h₁ ≫ E.proj)
      (z ≫ firstFst X ▷ V ≫ f ▷ V) := by rw [e₁]; exact h
  refine (Eq.trans ?_ (S.transportPoint_congr e₁ rfl h₂ h))
  rw [S.transportPoint_trans he₀ _ _ _ h₁ h₂ (h₁.trans h)]
  exact ((S.transportPoint_congr rfl hq.symm _ (.refl _)).trans
    (S.transportPoint_self he₀ _ (.refl _))).symm

end SatakeTheory.RankOne.LanglandsSpectral

end
