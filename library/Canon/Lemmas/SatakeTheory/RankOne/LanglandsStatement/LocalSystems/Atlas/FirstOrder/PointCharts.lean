import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.ChartMap.RestrictPoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Atlas.CechModel.Connections
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Atlas.FirstOrder.ChartDerivation

/-!
# Bundles with connection over algebras as derivations in a chart

Over a chart `j : Spec A ⟶ X` with a vector field `D`, a bundle with connection over an algebra
`R` is an affine torsor over `R ⊗ A` with a connection over `D`, and a morphism of bundles with
connection gives a map of these torsors that carries the one connection to the other.

## Main results

* `ClassicalLanglands.LocalSystemPoint.exists_chartConnection`
* `ClassicalLanglands.LocalSystemPoint.exists_hom_isRestriction`
* `ClassicalLanglands.LocalSystemPoint.exists_hom_isRestriction_restrict`: restriction to a
  smaller chart of an open.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open HopfAlgebra (AffineTorsor)
open SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct

namespace SatakeTheory.RankOne.ClassicalLanglands.LocalSystemPoint

open SatakeTheory.RankOne _root_.ClassicalLanglands _root_.ClassicalLanglands.LocalSystemPoint

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {A : Type u} [CommRing A] [Algebra k A] (j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X)
  (D : Derivation k A A) (P : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))

/-- A bundle with connection has a torsor over the chart with exactly one derivation of its
connection over the field. -/
theorem exists_chartConnection :
    ∃ (r : SchemeTorsor.AffineRestriction P.toBunPoint.torsor
        (prodChart j P.toBunPoint.algebra))
      (δ : Derivation k r.torsor.A r.torsor.A),
      r.torsor.IsConnectionOver (baseDerivation P.toBunPoint.algebra D) δ ∧
        P.connection.HasDerivation r δ := by
  obtain ⟨r⟩ := SchemeTorsor.exists_affineRestriction P.toBunPoint.torsor
    (prodChart j P.toBunPoint.algebra)
  obtain ⟨δ, ⟨h₁, h₂, h₃⟩, -⟩ := SchemeTorsor.ConnectionAlongFst.existsUnique_chartDerivation
    (C := P.connection) (r := r) (d := baseDerivation P.toBunPoint.algebra D) fun s => by simp
  exact ⟨r, δ, ⟨h₁, h₂⟩, h₃⟩

variable {j D} {P} {Q : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
  {r : SchemeTorsor.AffineRestriction P.toBunPoint.torsor (prodChart j P.toBunPoint.algebra)}
  {r' : SchemeTorsor.AffineRestriction Q.toBunPoint.torsor (prodChart j Q.toBunPoint.algebra)}
  {δ : Derivation k r.torsor.A r.torsor.A} {δ' : Derivation k r'.torsor.A r'.torsor.A}

/-- **A morphism of bundles with connection in a chart.** -/
theorem exists_hom_isRestriction (m : P ⟶ Q)
    (hδ : r.torsor.IsConnectionOver (baseDerivation P.toBunPoint.algebra D) δ)
    (hP : P.connection.HasDerivation r δ)
    (hδ' : r'.torsor.IsConnectionOver (baseDerivation Q.toBunPoint.algebra D) δ')
    (hQ : Q.connection.HasDerivation r' δ') :
    ∃ f : AffineTorsor.Hom (Algebra.TensorProduct.map m.toBunHom.map.hom (AlgHom.id k A))
        r.torsor r'.torsor,
      algHomEquivSpec f.toAlgHom ≫ r.point = r'.point ≫ m.toBunHom.torsor.hom ∧
        f.IsRestriction 1 δ δ' := by
  obtain ⟨f, hf⟩ := r.exists_hom r' m.toBunHom.torsor
    (algHomEquivSpec_map_prodChart m.toBunHom.map.hom (g := AlgHom.id k A)
      (by rw [algHomEquivSpec_id, Category.id_comp]))
  refine ⟨f, hf, fun a => ?_⟩
  exact SchemeTorsor.ConnectionAlongFst.HasDerivation.map_eq m.toBunHom.torsor m.comm f.toAlgHom hf
    _ f.map_algebraMap hδ.apply_algebraMap (fun s => by simp) hδ'.apply_algebraMap 1
    (fun b => BunG.TwoChartTorsor.AdjustedConnections.baseDerivation_map D m.toBunHom.map.hom b)
    hP hQ a

/-- The maps in the chart of composable morphisms compose. -/
theorem hom_comp_apply {S : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    {r'' : SchemeTorsor.AffineRestriction S.toBunPoint.torsor (prodChart j S.toBunPoint.algebra)}
    (m : P ⟶ Q) (n : Q ⟶ S)
    {f : AffineTorsor.Hom (Algebra.TensorProduct.map m.toBunHom.map.hom (AlgHom.id k A))
      r.torsor r'.torsor}
    (hf : algHomEquivSpec f.toAlgHom ≫ r.point = r'.point ≫ m.toBunHom.torsor.hom)
    {f' : AffineTorsor.Hom (Algebra.TensorProduct.map n.toBunHom.map.hom (AlgHom.id k A))
      r'.torsor r''.torsor}
    (hf' : algHomEquivSpec f'.toAlgHom ≫ r'.point = r''.point ≫ n.toBunHom.torsor.hom)
    {p : AffineTorsor.Hom (Algebra.TensorProduct.map (m ≫ n).toBunHom.map.hom (AlgHom.id k A))
      r.torsor r''.torsor}
    (hp : algHomEquivSpec p.toAlgHom ≫ r.point = r''.point ≫ (m ≫ n).toBunHom.torsor.hom)
    (a : r.torsor.A) : f'.toAlgHom (f.toAlgHom a) = p.toAlgHom a := by
  have hb : ∀ b, Algebra.TensorProduct.map (m ≫ n).toBunHom.map.hom (AlgHom.id k A) b =
      Algebra.TensorProduct.map n.toBunHom.map.hom (AlgHom.id k A)
        (Algebra.TensorProduct.map m.toBunHom.map.hom (AlgHom.id k A) b) := fun b => by
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rfl
  have h : f'.comp f hb = p := r.hom_ext r'' (by
    rw [AffineTorsor.Hom.comp_toAlgHom, algHomEquivSpec_comp_assoc, hf, reassoc_of% hf', hp]
    rfl)
  exact DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom h) a

/-- The field of a chart over the parameters along a map of charts. -/
theorem baseDerivation_map_chart {A' : Type u} [CommRing A'] [Algebra k A'] (R : Type u)
    [CommRing R] [Algebra k R] {g : A →ₐ[k] A'} {D' : Derivation k A' A'} {e : A'}
    (he : ∀ a, D' (g a) = e * g (D a)) (b : R ⊗[k] A) :
    baseDerivation R D' (Algebra.TensorProduct.map (AlgHom.id k R) g b) =
      ((1 : R) ⊗ₜ e) * Algebra.TensorProduct.map (AlgHom.id k R) g (baseDerivation R D b) := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul r a => simp [he]

variable (P) in
/-- **Restriction in charts.** The torsor with connection of a bundle over a chart of `X` maps to
that of its inverse image over a chart of `U` inside it, with the ratio of the fields as
factor. -/
theorem exists_hom_isRestriction_restrict {U : Over (Spec (CommRingCat.of k))}
    [IsSeparated U.hom] [SmoothOfRelativeDimension 1 U.hom] (i : U ⟶ X) {A' : Type u}
    [CommRing A'] [Algebra k A']
    {j' : (Spec (.of A')).asOver (Spec (.of k)) ⟶ U} {g : A →ₐ[k] A'}
    (w : algHomEquivSpec g ≫ j = j' ≫ i) {D' : Derivation k A' A'} {e : A'}
    (he : ∀ a, D' (g a) = e * g (D a))
    (hδ : r.torsor.IsConnectionOver (baseDerivation P.toBunPoint.algebra D) δ)
    (hP : P.connection.HasDerivation r δ)
    {r'' : SchemeTorsor.AffineRestriction (restrictObj i P).toBunPoint.torsor
      (prodChart j' P.toBunPoint.algebra)} {δ'' : Derivation k r''.torsor.A r''.torsor.A}
    (hδ'' : r''.torsor.IsConnectionOver (baseDerivation P.toBunPoint.algebra D') δ'')
    (hR : (restrictConnection i P).HasDerivation r'' δ'') :
    ∃ f : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k P.toBunPoint.algebra) g)
        r.torsor r''.torsor,
      algHomEquivSpec f.toAlgHom ≫ r.point = r''.point ≫ (restrictMap i P).hom ∧
        f.IsRestriction ((1 : P.toBunPoint.algebra) ⊗ₜ e) δ δ'' := by
  have w' : algHomEquivSpec (Algebra.TensorProduct.map (AlgHom.id k P.toBunPoint.algebra) g) ≫
      prodChart j P.toBunPoint.algebra =
        prodChart j' P.toBunPoint.algebra ≫ restrictBaseMap i P := by
    rw [algHomEquivSpec_map_prodChart (AlgHom.id k _) (g := g) w]
    exact show _ = prodChart j' _ ≫
      i ▷ (Spec (.of P.toBunPoint.algebra)).asOver (Spec (.of k)) by
        apply CartesianMonoidalCategory.hom_ext <;> simp
  obtain ⟨f, hf⟩ := r.exists_hom r'' (restrictMap i P) w'
  exact ⟨f, hf, fun a => SchemeTorsor.ConnectionAlongFst.HasDerivation.map_eq (restrictMap i P)
    (restrictMap_commutes i P) f.toAlgHom hf _ f.map_algebraMap hδ.apply_algebraMap
    (fun s => by simp) hδ''.apply_algebraMap _
    (baseDerivation_map_chart P.toBunPoint.algebra he) hP hR a⟩

end SatakeTheory.RankOne.ClassicalLanglands.LocalSystemPoint

end
