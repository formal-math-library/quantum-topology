import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.EquivalenceOverFibration
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.SymmetricMonoidalOfValues
import Canon.Lemmas.InfinityCat.TransportNaturality
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.LanglandsTheory.Family.RestrictionPieces

/-!
# Monoidal and left-tensored infinity-categories up to equivalence

Being a monoidal infinity-category, and being left tensored over one, depends only on the
infinity-categories over `N(Δᵒᵖ)` up to equivalence.

## Main results

* `Supplements.LeftActions.isDeltaMonoidal_of_isEquivalenceOver`
* `Supplements.LeftActions.isLeftTensored_of_isEquivalenceOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat

namespace Supplements.LeftActions

/-- An infinity-category over `N((Δⁿ)ᵒᵖ)` that is equivalent to one with `n` compatible tensor
products is one. -/
theorem isDeltaMonoidal_of_isEquivalenceOver {n : ℕ} {C D : SSet.{u}} {p : C ⟶ NDelta.{u} n}
    {q : D ⟶ NDelta.{u} n} {e : C ⟶ D} (he : IsEquivalenceOver p q e) (hp : IsDeltaMonoidal n p) :
    IsDeltaMonoidal n q := by
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have hC := hp.isCoCartesianFibration
  have hD := he.isCoCartesianFibration hC
  have := hC.1
  have := hD.1
  obtain ⟨heq, hec, -⟩ := CatTransfer.exists_inverse_preserving hC hD he
  refine ⟨hD, fun I => ?_⟩
  obtain ⟨F, hF, hE⟩ := hp.segal I
  choose G hG using fun c => IsAssociatedFunctor.exists_of_isCoCartesianFibration hD
    (NDelta.cellEdge I c)
  refine ⟨G, hG, (he.isEquivalence_fibreMap (NDelta.pt I)).of_comp_left ?_⟩
  refine (hE.comp (isEquivalence_pi_map (fun _ => fibreMap e heq (NDelta.corolla n)) fun _ =>
    he.isEquivalence_fibreMap (NDelta.corolla n))).of_areNaturallyEquivalent ?_
  have h₁ : Pi.lift F ≫ (Pi.lift fun c => Pi.π _ c ≫ fibreMap e heq (NDelta.corolla n)) =
      Pi.lift fun c => F c ≫ fibreMap e heq (NDelta.corolla n) :=
    Pi.hom_ext _ _ fun c => by
      rw [Category.assoc, Pi.lift_π, Pi.lift_π, ← Category.assoc, Pi.lift_π]
  have h₂ : fibreMap e heq (NDelta.pt I) ≫ Pi.lift G =
      Pi.lift fun c => fibreMap e heq (NDelta.pt I) ≫ G c :=
    Pi.hom_ext _ _ fun c => by rw [Category.assoc, Pi.lift_π, Pi.lift_π]
  rw [h₁, h₂]
  exact AreNaturallyEquivalent.pi_lift fun c =>
    (hF c).areNaturallyEquivalent_comp_fibreMap hD e heq hec (hG c)

/-- **A map equivalent to a left-tensored infinity-category is one**, if it is an isofibration. -/
theorem isLeftTensored_of_isEquivalenceOver {A B M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
    {r : M ⟶ A} {q : B ⟶ NDelta.{u} 1} {s : N ⟶ B} {a : A ⟶ B} {m : M ⟶ N}
    (hr : IsLeftTensored p r) (ha : IsEquivalenceOver p q a)
    (hm : IsEquivalenceOver (r ≫ p) (s ≫ q) m) (hma : AreNaturallyEquivalentOver q (m ≫ s) (r ≫ a))
    (hs : InfinityCat.IsIsofibration s) : IsLeftTensored q s := by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have hp := hr.isDeltaMonoidal.isCoCartesianFibration
  have hq := ha.isCoCartesianFibration hp
  have hM := hr.isCoCartesianFibration
  have hN := hm.isCoCartesianFibration hM
  have := hp.1
  have := hq.1
  have := hM.1
  have := hN.1
  obtain ⟨haq, hac, -⟩ := CatTransfer.exists_inverse_preserving hp hq ha
  obtain ⟨hmq, hmc, m', hm', hmc', hmm', hm'm⟩ := CatTransfer.exists_inverse_preserving hM hN hm
  refine ⟨isDeltaMonoidal_of_isEquivalenceOver ha hr.isDeltaMonoidal, hs, hN, fun e he => ?_,
    fun n => ?_⟩
  · have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_right s rfl hm'm
    have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left m' hma
    rw [Category.id_comp, Category.assoc] at h₁
    refine (CatTransfer.isCoCartesianEdge_app_iff hq (CatTransfer.areNaturallyEquivalentOver_trans
      hq (CatTransfer.areNaturallyEquivalentOver_symm hq h₁) h₂) e).2 ?_
    exact hac _ (hr.isCoCartesianEdge_map _ (hmc' e he))
  · obtain ⟨F, hF, hE⟩ := hr.segal n
    obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hN
      (NDelta.lastVertexEdge n)
    refine ⟨G, hG, (hm.isEquivalence_fibreMap _).of_comp_left ?_⟩
    refine (hE.comp (LanglandsTheory.isEquivalence_tensorHom (ha.isEquivalence_fibreMap _)
      (hm.isEquivalence_fibreMap _))).of_areNaturallyEquivalent ?_
    rw [lift_map, comp_lift]
    refine AreNaturallyEquivalent.prod_lift ?_
      (hF.areNaturallyEquivalent_comp_fibreMap hN m hmq hmc hG)
    have h := (hma.fibreMap (p := r ≫ p) (hF := by rw [Category.assoc, hmq])
      (hG := by rw [Category.assoc, haq]) (NDelta.pt fun _ => ⦋n⦌)).symm
    refine (congrArg₂ AreNaturallyEquivalent ((cancel_mono (fibre q _).ι).1 ?_)
      ((cancel_mono (fibre q _).ι).1 ?_)).mp h <;>
      simp only [Category.assoc, Straightening.fibreMap_ι, Straightening.fibreMap_ι_assoc]

end Supplements.LeftActions
