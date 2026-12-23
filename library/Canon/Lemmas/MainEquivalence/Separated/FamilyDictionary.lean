import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionTransport
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction
import Canon.Lemmas.MainEquivalence.Connected.FamilyConnection
import Canon.Lemmas.MainEquivalence.Separated.ChartTransport
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ClassicalPoint

/-!
# Local systems as families on two charts with connection

For a two-chart cover of a curve, with vector fields dual to étale coordinates of the charts, a
bundle with connection along the curve is a family of torsors on the charts with connection, and
its maps are the horizontal maps of the families. So it is for reductions to other groups.

## Main definitions

* `ClassicalLanglands.Picard.TwoChartCurve.CoordinateFields.IsDual`: fields of étale coordinates.
* `MainEquivalence.IsConnectionOf`: the connection of a family is that of a bundle.

## Main results

* `MainEquivalence.exists_isConnectionOf`, `MainEquivalence.exists_isConnectionOf_mk`: connections
  on bundles and on families correspond.
* `MainEquivalence.isHorizontal_hom`, `MainEquivalence.exists_hom_of_isHorizontal`: so do maps.
* `MainEquivalence.isCompatible_of_familyAlong`: reductions.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  ClassicalLanglands ClassicalLanglands.BunG
open AlgebraicGeometry.SchemeTorsor (AffineRestriction MapOver ConnectionAlongFst pointAlong
  pointAlong_congr)
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open ClassicalLanglands.BunG.TwoChartTorsor (FamilyConnection)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open HopfAlgebra (AffineTorsor)
open LanglandsSpectral (FamilyAlong TorsorMapAlong)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)
open SatakeTheory.CoarseFunctor.Krichever (restriction₀ restriction₁ restrictionOfMapOver
  restrictionOfMapOver_point exists_connection_of_model)
open scoped TensorProduct

/-- The vector fields of the charts are dual to étale coordinates. -/
structure ClassicalLanglands.Picard.TwoChartCurve.CoordinateFields.IsDual {k : Type u} [Field k]
    {C : TwoChartCurve k} (E : C.CoordinateFields) : Prop where
  exists₀ : ∃ φ : Polynomial k →ₐ[k] C.A₀, φ.toRingHom.Etale ∧ E.D₀ (φ Polynomial.X) = 1
  exists₁ : ∃ φ : Polynomial k →ₐ[k] C.A₁, φ.toRingHom.Etale ∧ E.D₁ (φ Polynomial.X) = 1

/-- Horizontal maps of families carry the connections over the overlap to each other. -/
theorem ClassicalLanglands.BunG.TwoChartTorsor.Hom.IsHorizontal.map_conn {k H : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {E : C.CoordinateFields}
    {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {f : R →ₐ[k] R'}
    {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {h : TwoChartTorsor.Hom f T T'}
    {K : FamilyConnection E T} {K' : FamilyConnection E T'} (hh : h.IsHorizontal K K') (a : T.P.A) :
    h.map (K.conn a) = K'.conn (h.map a) := by
  have e₁ : ∀ x, h.map (T.ι₁.toAlgHom x) = T'.ι₁.toAlgHom (h.map₁ x) := DFunLike.congr_fun h.comm₁
  have e₂ : ∀ x, K'.conn₁ (h.map₁ x) = h.map₁ (K.conn₁ x) := fun x =>
    (hh.isRestriction₁ x).trans (by rw [map_one, one_mul]; rfl)
  induction a using T.ι₁.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul b x =>
    rw [Derivation.leibniz, K.isConnection.apply_algebraMap, K.isRestriction₁, map_one, one_mul,
      map_add, map_mul, Derivation.leibniz]
    simp only [smul_eq_mul, map_mul, e₁, h.map_algebraMap, K'.isConnection.apply_algebraMap,
      K'.isRestriction₁ _, map_one, one_mul, e₂]
    rw [TwoChartTorsor.AdjustedConnections.baseDerivation_map, one_mul]

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- The derivation of a connection on a chart restricts to the one on a smaller chart. -/
theorem isRestriction_of_hasDerivation [IsSeparated X.hom] {R A A' : Type u} [CommRing R]
    [Algebra k R] [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} {j' : (Spec (.of A')).asOver (Spec (.of k)) ⟶ X}
    {r : AffineRestriction P (prodChart j R)} {r' : AffineRestriction P (prodChart j' R)}
    {ψ : R ⊗[k] A →ₐ[k] R ⊗[k] A'} {f : AffineTorsor.Hom ψ r.torsor r'.torsor}
    (hf : algHomEquivSpec f.toAlgHom ≫ r.point = r'.point) {D : Derivation k A A}
    {D' : Derivation k A' A'} {δ : Derivation k r.torsor.A r.torsor.A}
    {δ' : Derivation k r'.torsor.A r'.torsor.A}
    (hδ : r.torsor.IsConnectionOver (baseDerivation R D) δ)
    (hδ' : r'.torsor.IsConnectionOver (baseDerivation R D') δ') {e : R ⊗[k] A'}
    (he : ∀ b, baseDerivation R D' (ψ b) = e * ψ (baseDerivation R D b))
    {c : P.ConnectionAlongFst} (hc : c.HasDerivation r δ) (hc' : c.HasDerivation r' δ') :
    f.IsRestriction e δ δ' :=
  ConnectionAlongFst.HasDerivation.map_eq (MapOver.idMap P rfl)
    (MapOver.commutes_idMap P rfl rfl (by simp) (by simp) c.iso) f.toAlgHom
    (hf.trans (Category.comp_id _).symm) _ f.map_algebraMap hδ.apply_algebraMap
    (fun s => by simp) hδ'.apply_algebraMap _ he hc hc'

variable [IsAlgClosed k] [Algebra.FinitePresentation k H] [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom}

section Model

variable {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C.toTwoChartCurve R}
  (M : Model T)

/-- The torsor over the overlap maps to the bundle of a family. -/
def overlapMap :
    MapOver (prodChart (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ C.ι₀) R) T.P.torsor M.E where
  hom := T.ι₀.specMap ≫ M.q₀
  isPullback := by
    have e : algHomEquivSpec ((C.toTwoChartCurve.res₀ R).restrictScalars k) ≫ C.chart₀ R =
        prodChart (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ C.ι₀) R := by
      rw [show (C.toTwoChartCurve.res₀ R).restrictScalars k =
        Algebra.TensorProduct.map (AlgHom.id k R) C.toTwoChartCurve.i₀ from
          Algebra.TensorProduct.ext' fun _ _ ↦ rfl]
      exact (algHomEquivSpec_map_prodChart _ rfl).trans (by
        rw [algHomEquivSpec_id, MonoidalCategory.whiskerLeft_id, Category.comp_id])
    exact e ▸ (T.ι₀.isBaseChange.comp M.isRealisation.isBaseChange₀).isPullback
  act_hom := (T.ι₀.isBaseChange.comp M.isRealisation.isBaseChange₀).act

/-- The restriction of the bundle of a family to the overlap. -/
def restrictionOverlap :
    AffineRestriction M.E (prodChart (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ C.ι₀) R) :=
  restrictionOfMapOver T.P (overlapMap M)

theorem restriction₀_point : (restriction₀ M).point = M.q₀ :=
  restrictionOfMapOver_point T.P₀ _

theorem restriction₁_point : (restriction₁ M).point = M.q₁ :=
  restrictionOfMapOver_point T.P₁ _

theorem restrictionOverlap_point : (restrictionOverlap M).point = T.ι₀.specMap ≫ M.q₀ :=
  restrictionOfMapOver_point T.P (overlapMap M)

end Model

variable {E : C.toTwoChartCurve.CoordinateFields}
  {b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (W : Restriction C b)

/-- A bundle with its restrictions to the charts is a model of their family. -/
abbrev model : Model W.family :=
  ⟨b.torsor, W.map₀, W.map₁, W.isRealisation⟩

variable {W} in
/-- The connections of a family on the charts are those of a connection on the bundle. -/
structure IsConnectionOf (K : FamilyConnection E W.family) (c : b.torsor.ConnectionAlongFst) :
    Prop where
  hasDerivation₀ : c.HasDerivation (restriction₀ (model W)) K.conn₀
  hasDerivation₁ : c.HasDerivation (restriction₁ (model W)) K.conn₁

variable (E) in
/-- **A connection on a bundle gives one on its family.** -/
theorem exists_isConnectionOf (c : b.torsor.ConnectionAlongFst) :
    ∃ K : FamilyConnection E W.family, IsConnectionOf K c := by
  obtain ⟨δ₀, ⟨a₀, b₀, h₀⟩, -⟩ := ConnectionAlongFst.existsUnique_chartDerivation (C := c)
    (r := restriction₀ (model W)) (d := baseDerivation b.algebra E.D₀) fun s => by simp
  obtain ⟨δ₁, ⟨a₁, b₁, h₁⟩, -⟩ := ConnectionAlongFst.existsUnique_chartDerivation (C := c)
    (r := restriction₁ (model W)) (d := baseDerivation b.algebra E.D₁) fun s => by simp
  obtain ⟨δ, ⟨a, b', h⟩, -⟩ := ConnectionAlongFst.existsUnique_chartDerivation (C := c)
    (r := restrictionOverlap (model W)) (d := baseDerivation b.algebra E.D) fun s => by simp
  have e₀ : algHomEquivSpec W.family.ι₀.toAlgHom ≫ (restriction₀ (model W)).point =
      (restrictionOverlap (model W)).point := by
    rw [restriction₀_point, restrictionOverlap_point]
    rfl
  have e₁ : algHomEquivSpec W.family.ι₁.toAlgHom ≫ (restriction₁ (model W)).point =
      (restrictionOverlap (model W)).point := by
    rw [restriction₁_point, restrictionOverlap_point]
    exact W.isRealisation.comm.symm
  exact ⟨⟨δ₀, δ₁, δ, ⟨a₀, b₀⟩, ⟨a₁, b₁⟩, ⟨a, b'⟩,
    isRestriction_of_hasDerivation (r := restriction₀ (model W))
      (r' := restrictionOverlap (model W)) (f := W.family.ι₀) e₀ ⟨a₀, b₀⟩ ⟨a, b'⟩
      (E.baseDerivation_res₀ b.algebra) h₀ h,
    isRestriction_of_hasDerivation (r := restriction₁ (model W))
      (r' := restrictionOverlap (model W)) (f := W.family.ι₁) e₁ ⟨a₁, b₁⟩ ⟨a, b'⟩
      (E.baseDerivation_res₁ b.algebra) h₁ h⟩, h₀, h₁⟩

/-- **Every family with connection is that of a bundle with connection.** -/
theorem exists_isConnectionOf_mk (hE : E.IsDual) {R : CommAlgCat.{u} k}
    {T : TwoChartTorsor H C.toTwoChartCurve R} (K : FamilyConnection E T) :
    ∃ (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) _) (c : P.ConnectionAlongFst)
      (q₀ : T.P₀.torsor.tot ⟶ P.tot) (q₁ : T.P₁.torsor.tot ⟶ P.tot)
      (h : IsRealisation P T q₀ q₁),
      IsConnectionOf (b := (⟨R, P⟩ : BunPoint X _)) (W := ⟨T, q₀, q₁, h⟩) K c := by
  obtain ⟨M⟩ := nonempty_model T
  obtain ⟨φ₀, hφ₀, hD₀⟩ := hE.exists₀
  obtain ⟨φ₁, hφ₁, hD₁⟩ := hE.exists₁
  obtain ⟨c, h₀, h₁⟩ := exists_connection_of_model M hφ₀ hφ₁ hD₀ hD₁ K.isConnection₀
    K.isConnection₁ K.isRestriction₀ K.isRestriction₁
  exact ⟨M.E, c, M.q₀, M.q₁, M.isRealisation, h₀, h₁⟩

variable {W} {K : FamilyConnection E W.family}

/-- A map of bundles that intertwines the connections on the charts carries points along the
connections. -/
theorem IsConnectionOf.pointAlong_comp (hE : E.IsDual) {H' : Type u} [CommRing H']
    [HopfAlgebra k H'] [Algebra.FinitePresentation k H']
    {b' : BunPoint X ((Spec (.of H')).asOver (Spec (.of k)))} {W' : Restriction C b'}
    {K' : FamilyConnection E W'.family} {c : b.torsor.ConnectionAlongFst}
    {c' : b'.torsor.ConnectionAlongFst} (hK : IsConnectionOf K c) (hK' : IsConnectionOf K' c')
    {φ₀ : W.family.P₀.A →ₐ[k] W'.family.P₀.A} (hφ₀ : ∀ a, φ₀ (K.conn₀ a) = K'.conn₀ (φ₀ a))
    {φ₁ : W.family.P₁.A →ₐ[k] W'.family.P₁.A} (hφ₁ : ∀ a, φ₁ (K.conn₁ a) = K'.conn₁ (φ₁ a))
    {w : b'.torsor.tot ⟶ b.torsor.tot} (hw₀ : algHomEquivSpec φ₀ ≫ W.map₀ = W'.map₀ ≫ w)
    (hw₁ : algHomEquivSpec φ₁ ≫ W.map₁ = W'.map₁ ≫ w)
    {f : X ⊗ (algSpec (.of k)).obj (op b'.algebra) ⟶ X ⊗ (algSpec (.of k)).obj (op b.algebra)}
    {g : firstOver X ⊗ (algSpec (.of k)).obj (op b'.algebra) ⟶
      firstOver X ⊗ (algSpec (.of k)).obj (op b.algebra)}
    (hf : w ≫ b.torsor.proj = b'.torsor.proj ≫ f) (hg : g ≫ firstFst X ▷ _ = firstFst X ▷ _ ≫ f)
    {T : Type u} [CommRing T] [Algebra k T] (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ _)
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ b'.torsor.tot)
    (hp : p ≫ b'.torsor.proj = a ≫ firstSnd X ▷ _)
    (hp' : (p ≫ w) ≫ b.torsor.proj = (a ≫ g) ≫ firstSnd X ▷ _) :
    pointAlong c'.iso a p hp ≫ w = pointAlong c.iso (a ≫ g) (p ≫ w) hp' := by
  obtain ⟨φ, hφ, hD₀⟩ := hE.exists₀
  obtain ⟨φ', hφ', hD₁⟩ := hE.exists₁
  let _ : Algebra (Polynomial k) C.toTwoChartCurve.A₀ := φ.toRingHom.toAlgebra
  let _ : Algebra (Polynomial k) C.toTwoChartCurve.A₁ := φ'.toRingHom.toAlgebra
  have : IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₀ :=
    .of_algebraMap_eq' φ.comp_algebraMap.symm
  have : IsScalarTower k (Polynomial k) C.toTwoChartCurve.A₁ :=
    .of_algebraMap_eq' φ'.comp_algebraMap.symm
  have : Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₀ := hφ
  have : Algebra.Etale (Polynomial k) C.toTwoChartCurve.A₁ := hφ'
  have e₀ : algHomEquivSpec φ₀ ≫ (restriction₀ (model W)).point =
      (restriction₀ (model W')).point ≫ w := by
    rw [restriction₀_point, restriction₀_point]
    exact hw₀
  have e₁ : algHomEquivSpec φ₁ ≫ (restriction₁ (model W)).point =
      (restriction₁ (model W')).point ≫ w := by
    rw [restriction₁_point, restriction₁_point]
    exact hw₁
  exact pointAlong_comp_of_isOpenPair (r₀ := restriction₀ (model W)) (r₁ := restriction₁ (model W))
    (r₀' := restriction₀ (model W')) (r₁' := restriction₁ (model W')) hf hg a p hp hp'
    C.isOpenPair_ι hD₀ hD₁ K'.isConnection₀ K'.isConnection₁ hK.hasDerivation₀ hK.hasDerivation₁
    hK'.hasDerivation₀ hK'.hasDerivation₁ hφ₀ hφ₁ e₀ e₁

section Maps

variable {σ τ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
  {W : Restriction C σ.toBunPoint} {W' : Restriction C τ.toBunPoint}
  {K : FamilyConnection E W.family} {K' : FamilyConnection E W'.family}
  (hK : IsConnectionOf K σ.connection) (hK' : IsConnectionOf K' τ.connection)

include hK hK'

/-- **Maps of bundles with connection are horizontal on the families.** -/
theorem isHorizontal_hom (m : σ ⟶ τ) : (W.hom W' m.toBunHom).IsHorizontal K K' := by
  have h := W.hom_spec W' m.toBunHom
  have e₀ : algHomEquivSpec (W.hom W' m.toBunHom).hom₀.toAlgHom ≫ (restriction₀ (model W)).point =
      (restriction₀ (model W')).point ≫ m.toBunHom.torsor.hom := by
    rw [restriction₀_point, restriction₀_point]
    exact h.1
  have e₁ : algHomEquivSpec (W.hom W' m.toBunHom).hom₁.toAlgHom ≫ (restriction₁ (model W)).point =
      (restriction₁ (model W')).point ≫ m.toBunHom.torsor.hom := by
    rw [restriction₁_point, restriction₁_point]
    exact h.2
  constructor
  · exact ConnectionAlongFst.HasDerivation.map_eq (r := restriction₀ (model W))
      (r' := restriction₀ (model W')) m.toBunHom.torsor m.comm _ e₀ _
      (W.hom W' m.toBunHom).hom₀.map_algebraMap K.isConnection₀.apply_algebraMap (fun s => by simp)
      K'.isConnection₀.apply_algebraMap 1
      (fun b => TwoChartTorsor.AdjustedConnections.baseDerivation_map E.D₀ m.toBunHom.map.hom b)
      hK.hasDerivation₀ hK'.hasDerivation₀
  · exact ConnectionAlongFst.HasDerivation.map_eq (r := restriction₁ (model W))
      (r' := restriction₁ (model W')) m.toBunHom.torsor m.comm _ e₁ _
      (W.hom W' m.toBunHom).hom₁.map_algebraMap K.isConnection₁.apply_algebraMap (fun s => by simp)
      K'.isConnection₁.apply_algebraMap 1
      (fun b => TwoChartTorsor.AdjustedConnections.baseDerivation_map E.D₁ m.toBunHom.map.hom b)
      hK.hasDerivation₁ hK'.hasDerivation₁

/-- **Horizontal maps of the families are maps of bundles with connection.** -/
theorem exists_hom_of_isHorizontal (hE : E.IsDual)
    {f : σ.toBunPoint.algebra ⟶ τ.toBunPoint.algebra}
    {φ : TwoChartTorsor.Hom f.hom W.family W'.family} (hφ : φ.IsHorizontal K K') :
    ∃ m : σ ⟶ τ, m.toBunHom.map = f ∧ (W.hom W' m.toBunHom).maps = φ.maps := by
  obtain ⟨t, rfl⟩ := W.exists_hom_eq W' φ
  have h := W.hom_spec W' ⟨f, t⟩
  exact ⟨⟨⟨f, t⟩, t.commutes_of_pointAlong fun T _ _ a p hp => hK.pointAlong_comp hE hK'
    (fun a => ((hφ.isRestriction₀ a).trans (by rw [map_one, one_mul])).symm)
    (fun a => ((hφ.isRestriction₁ a).trans (by rw [map_one, one_mul])).symm) h.1 h.2
    t.isPullback.w (whisker_exchange (firstFst X) _) a p hp _⟩, rfl, rfl⟩

end Maps

/-- **Horizontal reductions of families are compatible with the connections.** -/
theorem isCompatible_of_familyAlong (hE : E.IsDual) {H' : Type u} [CommRing H'] [HopfAlgebra k H']
    [Algebra.FinitePresentation k H'] {π : H →ₐc[k] H'} {R : CommAlgCat.{u} k}
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ (algSpec (.of k)).obj (op R))}
    {Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ (algSpec (.of k)).obj (op R))}
    {W : Restriction C (⟨R, P⟩ : BunPoint X _)} {W' : Restriction C (⟨R, Q⟩ : BunPoint X _)}
    {K : FamilyConnection E W.family} {K' : FamilyConnection E W'.family}
    {c : P.ConnectionAlongFst} {c' : Q.ConnectionAlongFst} (hK : IsConnectionOf K c)
    (hK' : IsConnectionOf K' c') {r : FamilyAlong π W.family W'.family}
    (hr₀ : ∀ a, r.hom₀.toAlgHom (K.conn₀ a) = K'.conn₀ (r.hom₀.toAlgHom a))
    (hr₁ : ∀ a, r.hom₁.toAlgHom (K.conn₁ a) = K'.conn₁ (r.hom₁.toAlgHom a))
    {w : TorsorMapAlong π Q P} (hw₀ : algHomEquivSpec r.hom₀.toAlgHom ≫ W.map₀ = W'.map₀ ≫ w.hom)
    (hw₁ : algHomEquivSpec r.hom₁.toAlgHom ≫ W.map₁ = W'.map₁ ≫ w.hom) :
    w.IsCompatible c' c :=
  w.isCompatible_of_affinePointAlong fun T _ _ a p hp =>
    (hK.pointAlong_comp hE hK' hr₀ hr₁ hw₀ hw₁ (f := 𝟙 _) (g := 𝟙 _)
      (by rw [w.hom_proj, Category.comp_id]) (by rw [Category.comp_id, Category.id_comp]) a p hp
      (by rw [Category.assoc, w.hom_proj, hp, Category.comp_id])).trans
        (pointAlong_congr c.iso _ _ _ (Category.comp_id a) rfl)

end MainEquivalence

end
