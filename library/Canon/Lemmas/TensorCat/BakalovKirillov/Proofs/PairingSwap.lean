/-
The exchange of the two factors of the symmetric object of a modular functor.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.Gluing
import Canon.Lemmas.TensorCat.BakalovKirillov.Proofs.PairMap
import Canon.Lemmas.TensorCat.BakalovKirillov.Proofs.Swap.Exchange
import Canon.Lemmas.TensorCat.BakalovKirillov.Proofs.Swap.Flip
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.SwapGluing
import Canon.TensorCat.ExtendedModularFunctor.Proofs.HoledTorus.SeamTwists

/-!
# The exchange of the two factors and the ribbon structure

A summand `i ⊠ j` of the symmetric object of a modular functor gives a pairing of `j` and `i` by the
gluing of two spheres. Two spheres with two holes each may be glued in either order; comparing the
two shows that the exchange of the factors turns this pairing into the one of `i` and `j` given by
the twist and the braiding.

## Main results

* `TensorCat.BakalovKirillov.RibbonData.pairing_swap`.
-/

universe v u

open CategoryTheory MonoidalCategory Set
open BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor
open BordismPresentation.ModularFunctor.Labels
open FurtherTheory.SMoveTorus (threeHoledStandard)
open StatementNotions.HoledTorus (swapUnion)
open scoped TensorProduct

noncomputable section

namespace TensorCat.BakalovKirillov

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] {F : ModularFunctor C} {θ : 𝟭 C ≅ 𝟭 C} (D : RibbonData F θ)

/-- The vector of a word of two letters, for the two orders of the holes. -/
theorem RibbonData.sphereIso_symm_flip {S : ParametrizedSurface} (P : StandardSphere S 2)
    {l : S.index → C} {V W : C} (hs : [V, W] = List.ofFn fun k => l ((flip P).order k))
    (ht : [W, V] = List.ofFn fun k => l (P.order k)) (x : 𝟙_ C ⟶ tensorWord [V, W]) :
    (D.sphereIso P l).symm ((x ≫ twistAt θ [] V [W] ≫ braidAt [] V W []) ≫
        eqToHom (congrArg tensorWord ht)) =
      (D.sphereIso (flip P) l).symm (x ≫ eqToHom (congrArg tensorWord hs)) := by
  rw [LinearEquiv.symm_apply_eq, D.sphereIso_flip P hs.symm ht, LinearEquiv.apply_symm_apply]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- **The two orders of a gluing.** Contracting the words of two glued spheres and exchanging the
letters of all three is the contraction by the other pairing. -/
theorem RibbonData.exchange {S S' X T : ParametrizedSurface} (P : StandardSphere S (1 + 1))
    (P' : StandardSphere S' (1 + 1)) (U : Union S S' X)
    (G : Gluing X (U.indexEquiv.symm (.inr (P'.order 0)))
      (U.indexEquiv.symm (.inl (P.order (Fin.last 1)))) T)
    (Q : StandardSphere T (1 + 1))
    (hlow : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.lower ∪ Sum.inr '' P'.lower) ∩ X.body) ⊆ Q.lower)
    (hupp : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.upper ∪ Sum.inr '' P'.upper) ∩ X.body) ⊆ Q.upper)
    (hfst : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.castAdd 1 k))) = .inl (P.order k.castSucc))
    (hsnd : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.natAdd 1 k))) = .inr (P'.order k.succ))
    (i j : SimpleClass C) (r : F.R.mult i j) (V W : C) (u : 𝟙_ C ⟶ tensorWord [V, i.out])
    (v : 𝟙_ C ⟶ tensorWord [j.out, W]) :
    (λ_ (𝟙_ C)).inv ≫ ((v ≫ twistAt θ [] j.out [W] ≫ braidAt [] j.out W []) ⊗ₘ
        (u ≫ twistAt θ [] V [i.out] ≫ braidAt [] V i.out [])) ≫
          pairWord (D.pairing i j r) [W] [V] =
      ((λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ pairWord (D.pairing j i (F.R.swap i j r)) [V] [W]) ≫
        twistAt θ [] V [W] ≫ braidAt [] V W [] := by
  let l : T.index → C := fun k => ![W, V] (Q.order.symm k)
  let lS : S.index → C := fun k => ![W, j.out] (P.order.symm k)
  let lS' : S'.index → C := fun k => ![i.out, V] (P'.order.symm k)
  have hP : [W, j.out] = List.ofFn fun k => lS (P.order k) := by simp [lS]
  have hfP : [j.out, W] = List.ofFn fun k => lS ((flip P).order k) := by simp [lS, flip]
  have hP' : [i.out, V] = List.ofFn fun k => lS' (P'.order k) := by simp [lS']
  have hfP' : [V, i.out] = List.ofFn fun k => lS' ((flip P').order k) := by simp [lS', flip]
  have hQ : [W, V] = List.ofFn fun k => l (Q.order k) := by simp [l]
  have hfQ : [V, W] = List.ofFn fun k => l ((flip Q).order k) := by simp [l, flip]
  have hl : U.labels lS lS' = G.labels i.out j.out l := funext fun k => by
    rcases keep_cases G k with ⟨t, rfl⟩ | rfl | rfl
    · obtain ⟨s, rfl⟩ := Q.order.surjective t
      rw [labels_keep]
      fin_cases s
      · exact (union_labels_of_inl U _ _ (hfst 0)).trans (by simp [l, lS])
      · exact (union_labels_of_inr U _ _ (hsnd 0)).trans (by simp [l, lS'])
    · rw [labels_fst, union_labels_of_inr U _ _ (U.indexEquiv.apply_symm_apply _)]
      simp [lS']
    · rw [labels_snd, union_labels_of_inl U _ _ (U.indexEquiv.apply_symm_apply _)]
      simp [lS]
  have hc : U.labels lS lS' = (swapUnion U).labels lS' lS := funext fun k => by
    show Sum.elim lS lS' (U.indexEquiv k) = Sum.elim lS' lS (U.indexEquiv k).swap
    cases U.indexEquiv k <;> rfl
  have hg := labels_swap G (swapGluing G) rfl i.out j.out l
  have hhalf (A A' : _) (B : Set T.surface.carrier)
      (h : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' A ∪ Sum.inr '' A') ∩ X.body) ⊆ B) :
      (swapGluing G).toFun '' ((swapUnion U).homeo ⁻¹' (Sum.inl '' A' ∪ Sum.inr '' A) ∩ X.body) ⊆
        B := by
    refine (image_mono (inter_subset_inter_left _ fun x hx => ?_)).trans h
    have hs : (swapUnion U).homeo x = (U.homeo x).swap := rfl
    rcases hx with ⟨y, hy, e⟩ | ⟨y, hy, e⟩ <;> rw [hs] at e
    · exact Or.inr ⟨y, hy, (congrArg Sum.swap e).trans (Sum.swap_swap _)⟩
    · exact Or.inl ⟨y, hy, (congrArg Sum.swap e).trans (Sum.swap_swap _)⟩
  have hmap {k k' k'' : X.index → C} (e : k = k') (e' : k' = k'') (x : (F.space X).obj k) :
      (F.space X).map (eqToHom e') ((F.space X).map (eqToHom e) x) =
        (F.space X).map (eqToHom (e.trans e')) x := by
    subst e e'
    simp
  have hu (a : (F.space S).obj lS) (b : (F.space S').obj lS') :
      (F.unionIso (swapUnion U) lS' lS).symm (b ⊗ₜ a) =
        (F.space X).map (eqToHom hc) ((F.unionIso U lS lS').symm (a ⊗ₜ b)) := by
    rw [LinearEquiv.symm_apply_eq, F.unionIso_comm U (swapUnion U) (fun _ => rfl) (fun _ => rfl),
      LinearEquiv.apply_symm_apply, TensorProduct.comm_tmul]
  have hG (a : (F.space S).obj lS) (b : (F.space S').obj lS') :
      F.glue G l i j r ((F.space X).map (eqToHom hl) ((F.unionIso U lS lS').symm (a ⊗ₜ b))) =
        F.glue (swapGluing G) l j i (F.R.swap i j r) ((F.space X).map
          (eqToHom (hc.symm.trans (hl.trans hg)))
          ((F.unionIso (swapUnion U) lS' lS).symm (b ⊗ₜ a))) := by
    rw [← F.glue_swap G (swapGluing G) (fun _ _ => rfl) rfl l i j r hg, hu, hmap, hmap]
  have h1 := D.fusion P P' U G Q hlow hupp hfst hsnd l lS lS' i j r [W] [V] hl hP hP' hQ
    (v ≫ twistAt θ [] j.out [W] ≫ braidAt [] j.out W [])
    (u ≫ twistAt θ [] V [i.out] ≫ braidAt [] V i.out [])
  rw [D.sphereIso_symm_flip P hfP hP v, D.sphereIso_symm_flip P' hfP' hP' u] at h1
  have h2 := D.fusion (n := 1) (m := 1) (flip P') (flip P) (swapUnion U) (swapGluing G) (flip Q)
    (by rw [lower_flip, lower_flip, lower_flip]; exact hhalf _ _ _ hlow)
    (by rw [upper_flip, upper_flip, upper_flip]; exact hhalf _ _ _ hupp)
    (fun k => by
      fin_cases k
      exact congrArg Sum.swap (hsnd 0))
    (fun k => by
      fin_cases k
      exact congrArg Sum.swap (hfst 0))
    l lS' lS j i (F.R.swap i j r) [V] [W] (hc.symm.trans (hl.trans hg)) hfP' hfP hfQ u v
  have h3 := h1.symm.trans ((D.sphereIso_flip Q hfQ.symm hQ _).trans
    (congrArg (· ≫ eqToHom (congrArg tensorWord hfQ.symm) ≫ twistAt θ [] V [W] ≫ braidAt [] V W [] ≫
      eqToHom (congrArg tensorWord hQ)) ((congrArg (D.sphereIso (flip Q) l) (hG _ _)).trans h2)))
  rw [← cancel_mono (eqToHom (congrArg tensorWord hQ))]
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using h3

/-- **The exchange of the two factors** of the symmetric object gives the pairing on the other side
by the twist and the braiding. -/
theorem RibbonData.pairing_swap [RightRigidCategory C] (hθ : IsRibbon θ) (i j : SimpleClass C)
    (r : F.R.mult i j) : D.pairing j i (F.R.swap i j r) =
      θ.hom.app i.out ▷ j.out ≫ (β_ i.out j.out).hom ≫ D.pairing i j r := by
  obtain ⟨_, _, _, P, P', U, G, hlow, hupp, hfst, hsnd⟩ := exists_fusion_of_le (n := 1) (m := 1)
    one_le_two (rowSphereStandard threeHoledStandard (1 + 1))
  refine eq_of_exchange (t := fun X => θ.app X) (fun f => θ.hom.naturality f) hθ.2 fun V W u v => ?_
  have h := D.exchange P P' U G _ hlow hupp hfst hsnd i j r V W (word u) (word v)
  rw [word_braid, word_braid, pairWord_word, pairWord_word, word_braid] at h
  exact word_injective h

end TensorCat.BakalovKirillov
