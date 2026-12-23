import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.Locality
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.OpenPushforward
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartGluing
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.ConnectiveClasses

/-!
# Connective crystals are seen on open covers

Let two opens cover a scheme.  A crystal on the scheme is connective when its restrictions to the
opens are, since the vanishing of the homology of its values is local for the Zariski topology.

## Main results

* `SatakeTheory.mem_connectiveClasses_of_cover`
-/

universe u

open CategoryTheory Opposite Simplicial SSet AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsStatement LanglandsSpectral
open LanglandsTheory.CrystalPoint (schemePrestack openDeRham)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

omit [CharZero k] in
/-- A point of the de Rham prestack in an open comes from the de Rham prestack of the open. -/
theorem exists_dgPointsMap_openDeRham_eq (W : X.left.Opens)
    {z : (dgPoints (schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌}
    (hz : z.1.1 ∈ deRhamImage ((Scheme.schemePoints (CommRingCat.of k)).map (openι W))) :
    ∃ q, (dgPointsMap (openDeRham W)).app _ q = z := by
  have : Mono (openι W) := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono W.ι))
  obtain ⟨w, hw⟩ := (range_deRhamMap_ofFunctorMap _
    (Scheme.injective_schemePoints_map (openι W))).ge _
      ((InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hz)
  refine ⟨⟨(w, z.1.2), ?_⟩, Subtype.ext (Prod.ext hw rfl)⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj (openDeRham W))
    (op ⦋0⦌)) w).symm.trans ((congrArg ((schemePrestack X).deRham.proj.app _) hw).trans z.2)

/-- **Connective classes are seen on two opens** that cover the scheme. -/
theorem mem_connectiveClasses_of_cover {U V : X.left.Opens} (h : U ⊔ V = ⊤)
    {c : SheafClasses (schemePrestack X).deRham}
    (hc : pullbackClass (openDeRham U) c ∈ Tori.connectiveClasses _)
    (hc' : pullbackClass (openDeRham V) c ∈ Tori.connectiveClasses _) :
    c ∈ Tori.connectiveClasses _ := by
  obtain ⟨K, rfl⟩ := exists_sheafClass_eq c
  have key {W : X.left.Opens}
      (hW : pullbackClass (openDeRham W) (sheafClass K) ∈ Tori.connectiveClasses _)
      (z : (dgPoints (schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌)
      (hz : z.1.1 ∈ deRhamImage ((Scheme.schemePoints (CommRingCat.of k)).map (openι W)))
      (n : ℤ) (hn : n < 0) : ∀ a, ((valueTuple _ K z).obj a).toDGModule.HomologyVanishes n := by
    obtain ⟨q, rfl⟩ := exists_dgPointsMap_openDeRham_eq W hz
    obtain ⟨L, hL, hLK⟩ := hW
    rw [pullbackClass_sheafClass] at hLK
    obtain ⟨i⟩ := sheafClass_eq_iff.1 hLK
    rw [← valueTuple_pullback]
    exact fun a => (connectiveHo _).prop_of_iso i hL q a n hn
  have (W : X.left.Opens) : IsOpenImmersion (openι W).left :=
    inferInstanceAs (IsOpenImmersion W.ι)
  have hUV : Set.range (openι U).left ∪ Set.range (openι V).left = Set.univ := by
    rw [← TopologicalSpace.Opens.coe_top, ← h, TopologicalSpace.Opens.coe_sup]
    exact congrArg₂ _ U.range_ι V.range_ι
  exact ⟨K, fun y a n hn => homologyVanishes_of_cover (P := fun W : ({U, V} : Set X.left.Opens) =>
    deRhamImage ((Scheme.schemePoints (CommRingCat.of k)).map (openι W.1)))
      (fun W => isZariskiOpen_chart _) (fun x hx => (mem_chart_of_isField _ _ hUV x hx).elim
        (fun h => ⟨⟨U, .inl rfl⟩, h⟩) fun h => ⟨⟨V, .inr rfl⟩, h⟩) K n
          (fun z ⟨⟨W, hW⟩, hz⟩ => key (hW.elim (· ▸ hc) (· ▸ hc')) z hz n hn) y a, rfl⟩

end SatakeTheory

end
