import Canon.Lemmas.LanglandsSpectral.RK1.PullbackPoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.BundleMaps

/-!
# The bundles of a terminal rigidified family

Let a torsor on `X × S` with a connection along `X` and a point over the section along `p` be
terminal among such.  Then each bundle with connection of rank one over `R` with a point over the
section is that of a point of `S` over `R`, and two points with isomorphic bundles are equal.

## Main results

* `LanglandsSpectral.exists_pullbackPoint_hom_of_point`
* `LanglandsSpectral.eq_of_pullbackPoint_hom`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry DeRhamCrystal SatakeTheory.RankOne.DeRhamCrystal
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

/-- Composites of maps of families that carry the connections carry them. -/
theorem exists_composite_mapOver {k : CommRingCat.{u}} {X G S T T' : Over (Spec k)} [GrpObj G]
    [IsSeparated X.hom] {P : SchemeTorsor G (X ⊗ S)} {Q : SchemeTorsor G (X ⊗ T)}
    {R : SchemeTorsor G (X ⊗ T')} {c : P.ConnectionAlongFst} {c' : Q.ConnectionAlongFst}
    {c'' : R.ConnectionAlongFst} {h' : T' ⟶ T} {h : T ⟶ S} {h'' : T' ⟶ S} (he : h' ≫ h = h'')
    {m' : SchemeTorsor.MapOver (X ◁ h') R Q} {m : SchemeTorsor.MapOver (X ◁ h) Q P}
    (hm' : m'.Commutes (firstOver X ◁ h') (whisker_exchange (firstSnd X) h')
      (whisker_exchange (firstFst X) h') c''.iso c'.iso)
    (hm : m.Commutes (firstOver X ◁ h) (whisker_exchange (firstSnd X) h)
      (whisker_exchange (firstFst X) h) c'.iso c.iso) :
    ∃ n : SchemeTorsor.MapOver (X ◁ h'') R P,
      n.Commutes (firstOver X ◁ h'') (whisker_exchange (firstSnd X) h'')
        (whisker_exchange (firstFst X) h'') c''.iso c.iso ∧ n.hom = m'.hom ≫ m.hom := by
  have w : ∀ Y : Over (Spec k), Y ◁ h' ≫ Y ◁ h = Y ◁ h'' := fun Y =>
    (MonoidalCategory.whiskerLeft_comp Y h' h).symm.trans (congrArg (Y ◁ ·) he)
  exact ⟨m'.compOver m (w X), hm'.compOver hm (w X) (w (firstOver X)).symm _ _, rfl⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {S : Over (Spec (CommRingCat.of k))} {P : SchemeTorsor (multiplicativeGroup k) (X ⊗ S)}
  {c : P.ConnectionAlongFst} {σ : S ⟶ P.tot}
  (hterm : ∀ (T : Over (Spec (CommRingCat.of k))) (Q : SchemeTorsor (multiplicativeGroup k) (X ⊗ T))
    (c' : Q.ConnectionAlongFst) (σ' : T ⟶ Q.tot), σ' ≫ Q.proj = sectionAlong p T → ∃! h : T ⟶ S, ∃!
    m : SchemeTorsor.MapOver (X ◁ h) Q P, m.Commutes (firstOver X ◁ h) (whisker_exchange (firstSnd
    X) h) (whisker_exchange (firstFst X) h) c'.iso c.iso ∧ σ' ≫ m.hom = h ≫ σ)

omit [IsAlgClosed k] in
include hterm in
/-- **A bundle with a point over the section is that of a point of the terminal family.** -/
theorem exists_pullbackPoint_hom_of_point (A : LocalSystemPoint X (multiplicativeGroup k))
    {σ' : parameters A.toBunPoint.algebra ⟶ A.toBunPoint.torsor.tot}
    (hσ' : σ' ≫ A.toBunPoint.torsor.proj = sectionAlong p (parameters A.toBunPoint.algebra)) :
    ∃ (g : parameters A.toBunPoint.algebra ⟶ S)
      (n : pullbackPoint P c (⟨A.toBunPoint.algebra, g⟩ : SchemePoint S) ⟶ A),
      n.toBunHom.map = 𝟙 A.toBunPoint.algebra := by
  obtain ⟨g, ⟨m, ⟨hm, -⟩, -⟩, -⟩ := hterm _ A.toBunPoint.torsor A.connection σ' hσ'
  let a : SchemePoint S := ⟨A.toBunPoint.algebra, g⟩
  have w : ∀ Y : Over (Spec (CommRingCat.of k)),
      Y ◁ (algSpec (CommRingCat.of k)).map (𝟙 A.toBunPoint.algebra).op ≫
        Y ◁ LanglandsSpectral.pointMap a = Y ◁ g :=
    fun Y => by
      rw [← MonoidalCategory.whiskerLeft_comp]
      exact congrArg (Y ◁ ·) ((congrArg (· ≫ LanglandsSpectral.pointMap a)
        ((algSpec (CommRingCat.of k)).map_id _)).trans (Category.id_comp _))
  exact ⟨g, ⟨⟨𝟙 _, (pullbackPointToFamily P a).lift m _ (w X)⟩,
    SchemeTorsor.MapOver.Commutes.of_comp (w X)
      (SchemeTorsor.MapOver.lift_hom_fst _ _ _ (w X)).symm (w (firstOver X)).symm
      (pullbackPointToFamily_commutes P c a) hm⟩, rfl⟩

include hterm in
/-- A map of bundles with maps to the terminal family lies over their classifying maps. -/
theorem classifyingMap_eq_comp {A A' : LocalSystemPoint X (multiplicativeGroup k)} (m : A ⟶ A')
    {g : parameters A.toBunPoint.algebra ⟶ S} {g' : parameters A'.toBunPoint.algebra ⟶ S}
    {e : SchemeTorsor.MapOver (X ◁ g) A.toBunPoint.torsor P}
    {e' : SchemeTorsor.MapOver (X ◁ g') A'.toBunPoint.torsor P}
    (he : e.Commutes (firstOver X ◁ g) (whisker_exchange (firstSnd X) g)
      (whisker_exchange (firstFst X) g) A.connection.iso c.iso)
    (he' : e'.Commutes (firstOver X ◁ g') (whisker_exchange (firstSnd X) g')
      (whisker_exchange (firstFst X) g') A'.connection.iso c.iso)
    {τ : parameters A.toBunPoint.algebra ⟶ A.toBunPoint.torsor.tot}
    {τ' : parameters A'.toBunPoint.algebra ⟶ A'.toBunPoint.torsor.tot}
    (hτ : τ ≫ A.toBunPoint.torsor.proj = sectionAlong p (parameters A.toBunPoint.algebra))
    (hτ' : τ' ≫ A'.toBunPoint.torsor.proj = sectionAlong p (parameters A'.toBunPoint.algebra))
    (hg : τ ≫ e.hom = g ≫ σ) (hg' : τ' ≫ e'.hom = g' ≫ σ) :
    g' = (algSpec (CommRingCat.of k)).map m.toBunHom.map.op ≫ g := by
  obtain ⟨m', hmap, hcar⟩ := exists_hom_carrying_points p m hτ hτ'
  obtain ⟨h₀, -, huniq⟩ := hterm _ A'.toBunPoint.torsor A'.connection τ' hτ'
  have key : ∀ (h : parameters A'.toBunPoint.algebra ⟶ S)
      (n : SchemeTorsor.MapOver (X ◁ h) A'.toBunPoint.torsor P),
      n.Commutes (firstOver X ◁ h) (whisker_exchange (firstSnd X) h)
        (whisker_exchange (firstFst X) h) A'.connection.iso c.iso →
      τ' ≫ n.hom = h ≫ σ → h = h₀ := fun h n hn hn' =>
    huniq h ⟨n, ⟨hn, hn'⟩, fun n' hn'' => SchemeTorsor.rigidifiedMap_eq hτ'
      (surjective_app_snd_left p _ ⊤) (hn''.2.trans hn'.symm)⟩
  obtain ⟨n, hn, hn'⟩ := exists_composite_mapOver (h' := (algSpec _).map m'.toBunHom.map.op)
    (h := g) (h'' := (algSpec _).map m'.toBunHom.map.op ≫ g) rfl m'.comm he
  rw [← hmap]
  refine (key g' e' he' hg').trans (key _ n hn ?_).symm
  refine (congrArg (fun z => τ' ≫ z) hn').trans ((Category.assoc _ _ _).symm.trans ?_)
  refine ((congrArg (fun z => z ≫ e.hom) hcar).trans (Category.assoc _ _ _)).trans ?_
  exact ((congrArg (fun z => _ ≫ z) hg).trans (Category.assoc _ _ _).symm).trans
    (congrArg (fun f => ((algSpec (CommRingCat.of k)).map (Quiver.Hom.op f) ≫ g) ≫ σ) hmap.symm)

include hterm in
/-- **Points of the terminal family with isomorphic bundles are equal.** -/
theorem eq_of_pullbackPoint_hom (hσ : σ ≫ P.proj = sectionAlong p S) {R : CommAlgCat.{u} k}
    {g g' : parameters R ⟶ S}
    (m : pullbackPoint P c (⟨R, g⟩ : SchemePoint S) ⟶ pullbackPoint P c ⟨R, g'⟩)
    (hm : m.toBunHom.map = 𝟙 R) : g = g' := by
  have hsec : ∀ g : parameters R ⟶ S,
      (g ≫ σ) ≫ P.proj = sectionAlong p (parameters R) ≫ X ◁ g := fun g => by
    rw [Category.assoc, hσ, SchemeTorsor.sectionAlong_whiskerLeft]
  refine ((classifyingMap_eq_comp hterm m (g := g) (g' := g')
    (pullbackPointToFamily_commutes P c (⟨R, g⟩ : SchemePoint S))
    (pullbackPointToFamily_commutes P c (⟨R, g'⟩ : SchemePoint S))
    (τ := (pullbackPointToFamily P (⟨R, g⟩ : SchemePoint S)).isPullback.lift (g ≫ σ)
      (sectionAlong p (parameters R)) (hsec g))
    (τ' := (pullbackPointToFamily P (⟨R, g'⟩ : SchemePoint S)).isPullback.lift (g' ≫ σ)
      (sectionAlong p (parameters R)) (hsec g'))
    (IsPullback.lift_snd _ _ _ _) (IsPullback.lift_snd _ _ _ _)
    (IsPullback.lift_fst _ _ _ _) (IsPullback.lift_fst _ _ _ _)).trans ?_).symm
  rw [hm]
  exact (congrArg (fun z => z ≫ g) ((algSpec (CommRingCat.of k)).map_id _)).trans
    (Category.id_comp g)

end SatakeTheory.RankOne.LanglandsSpectral
