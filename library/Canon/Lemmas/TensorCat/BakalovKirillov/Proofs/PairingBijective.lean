/-
The pairings which a modular functor of Bakalov and Kirillov gives are all pairings.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.Gluing
import Canon.Lemmas.TensorCat.BakalovKirillov.PairSum
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Glue
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Existence

/-!
# The symmetric object of a modular functor

When the ribbon structure induced by a modular functor is that of a fusion category `C`, the
multiplicities of `i ⊠ j` in its symmetric object are the pairings of `j` and `i`: this follows from
gluing a sphere with two holes to one with three.

## Main results

* `TensorCat.BakalovKirillov.RibbonData.bijective_pairing`.
-/

universe v u

open CategoryTheory MonoidalCategory
open BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor
open FurtherTheory.SMoveTorus
open scoped TensorProduct DirectSum

noncomputable section

namespace TensorCat.BakalovKirillov

section Labels

variable {C : Type u} [Category.{v} C]

/-- The space of a surface does not change when its labels are rewritten. -/
theorem bijective_map_eqToHom {ι : Type} (F : (ι → C) ⥤ FGModuleCat.{0} ℂ) {l l' : ι → C}
    (h : l = l') : Function.Bijective (F.map (eqToHom h)).hom.hom := by
  subst h
  rw [eqToHom_refl, F.map_id]
  exact Function.bijective_id

/-- The labels of two glued spheres. -/
theorem exists_labels_fusion {S S' X T : ParametrizedSurface} (P : StandardSphere S 2)
    (P' : StandardSphere S' 3) (U : Union S S' X)
    (G : Gluing X (U.indexEquiv.symm (.inr (P'.order 0))) (U.indexEquiv.symm (.inl (P.order 1))) T)
    (Q : StandardSphere T 3) (h0 : U.indexEquiv (G.keep (Q.order 0)) = .inl (P.order 0))
    (h1 : U.indexEquiv (G.keep (Q.order 1)) = .inr (P'.order 1))
    (h2 : U.indexEquiv (G.keep (Q.order 2)) = .inr (P'.order 2)) (A B D V W : C) :
    U.labels (fun s => ![A, W] (P.order.symm s)) (fun s => ![V, B, D] (P'.order.symm s)) =
      G.labels V W fun t => ![A, B, D] (Q.order.symm t) := by
  funext j
  rcases Labels.keep_cases G j with ⟨k, rfl⟩ | rfl | rfl
  · rw [Labels.labels_keep]
    obtain ⟨n, rfl⟩ := Q.order.surjective k
    fin_cases n
    · simp [Union.labels, h0]
    · simp [Union.labels, h1]
    · simp [Union.labels, h2]
  · rw [Labels.labels_fst]
    simp [Union.labels]
  · rw [Labels.labels_snd]
    simp [Union.labels]

end Labels

/-- A sum of bilinear maps which is bijective, read through isomorphisms. -/
theorem exists_bijective_sum {k K P P' : Type*} [DecidableEq K] [Field k] {R M N : K → Type*}
    [∀ x, AddCommGroup (R x)] [∀ x, Module k (R x)] [∀ x, AddCommGroup (M x)]
    [∀ x, Module k (M x)] [∀ x, AddCommGroup (N x)] [∀ x, Module k (N x)] [AddCommGroup P]
    [Module k P] [AddCommGroup P'] [Module k P'] (b : ∀ x, R x →ₗ[k] N x →ₗ[k] P)
    (hb : Function.Bijective (DirectSum.toModule k K P fun x => TensorProduct.lift (b x)))
    (θ : ∀ x, M x ≃ₗ[k] N x) (ε : P ≃ₗ[k] P') :
    ∃ Φ : (⨁ x, R x ⊗[k] M x) →ₗ[k] P', Function.Bijective Φ ∧
      ∀ x r m, Φ (DirectSum.lof k K (fun x => R x ⊗[k] M x) x (r ⊗ₜ m)) = ε (b x r (θ x m)) := by
  let ι := DFinsupp.mapRange.linearEquiv fun x =>
    TensorProduct.congr (LinearEquiv.refl k (R x)) (θ x)
  let g := DirectSum.toModule k K P fun x => TensorProduct.lift (b x)
  refine ⟨ε.toLinearMap ∘ₗ g ∘ₗ ι.toLinearMap, ε.bijective.comp (hb.comp ι.bijective),
    fun x r m => ?_⟩
  have hι : ι (DirectSum.lof k K (fun x => R x ⊗[k] M x) x (r ⊗ₜ m)) =
      DirectSum.lof k K (fun x => R x ⊗[k] N x) x (r ⊗ₜ θ x m) :=
    DFinsupp.mapRange_single (hf := fun _ => map_zero _)
  change ε (g (ι (DirectSum.lof k K (fun x => R x ⊗[k] M x) x (r ⊗ₜ m)))) = _
  rw [hι, DirectSum.toModule_lof, TensorProduct.lift.tmul]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] {F : ModularFunctor C} {θ : 𝟭 C ≅ 𝟭 C}

/-- The vectors of two standard spheres, as those of their disjoint union before gluing; gluing
contracts them. -/
theorem RibbonData.exists_summand (D : RibbonData F θ) {S S' X T : ParametrizedSurface}
    (P : StandardSphere S (1 + 1)) (P' : StandardSphere S' (2 + 1)) (U : Union S S' X)
    (G : Gluing X (U.indexEquiv.symm (.inr (P'.order 0)))
      (U.indexEquiv.symm (.inl (P.order (Fin.last 1)))) T) (Q : StandardSphere T (1 + 2))
    (hlow : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.lower ∪ Sum.inr '' P'.lower) ∩ X.body) ⊆ Q.lower)
    (hup : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.upper ∪ Sum.inr '' P'.upper) ∩ X.body) ⊆ Q.upper)
    (hk : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.castAdd 2 k))) = .inl (P.order k.castSucc))
    (hk' : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.natAdd 1 k))) = .inr (P'.order k.succ))
    (l : T.index → C) (lS : S.index → C) (lS' : S'.index → C) (i j : SimpleClass C) (A B D' : C)
    (hl : U.labels lS lS' = G.labels i.out j.out l)
    (hS : [A] ++ [j.out] = List.ofFn fun k => lS (P.order k))
    (hS' : [i.out, B, D'] = List.ofFn fun k => lS' (P'.order k))
    (hT : [A, B, D'] = List.ofFn fun k => l (Q.order k)) :
    ∃ φ : ((𝟙_ C ⟶ tensorWord ([A] ++ [j.out])) ⊗[ℂ] (𝟙_ C ⟶ tensorWord [i.out, B, D'])) ≃ₗ[ℂ]
        (F.space X).obj (G.labels i.out j.out l),
      ∀ r u v, D.sphereIso Q l (F.glue G l i j r (φ (u ⊗ₜ v))) ≫
          eqToHom (congrArg tensorWord hT.symm) =
        (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ pairWord (D.pairing i j r) [A] [B, D'] := by
  refine ⟨(TensorProduct.congr
    ((Linear.homCongr ℂ (Iso.refl _) (eqToIso (congrArg tensorWord hS))).trans
      (D.sphereIso P lS).symm)
    ((Linear.homCongr ℂ (Iso.refl _) (eqToIso (congrArg tensorWord hS'))).trans
      (D.sphereIso P' lS').symm)).trans ((F.unionIso U lS lS').symm.trans
        (LinearEquiv.ofBijective _ (bijective_map_eqToHom (F.space X) hl))), fun r u v => ?_⟩
  have hf := D.fusion P P' U G Q hlow hup hk hk' l lS lS' i j r [A] [B, D'] hl hS hS' hT u v
  have hu : Linear.homCongr ℂ (Iso.refl (𝟙_ C)) (eqToIso (congrArg tensorWord hS)) u =
      u ≫ eqToHom (congrArg tensorWord hS) := by simp [Linear.homCongr]
  have hv : Linear.homCongr ℂ (Iso.refl (𝟙_ C)) (eqToIso (congrArg tensorWord hS')) v =
      v ≫ eqToHom (congrArg tensorWord hS') := by simp [Linear.homCongr]
  rw [← hu, ← hv] at hf
  refine (congrArg (· ≫ eqToHom (congrArg tensorWord hT.symm)) hf).trans ?_
  simp

/-- Contracting the words of two glued spheres by the pairings gives each vector of the word of the
glued sphere once. -/
theorem RibbonData.exists_contraction (D : RibbonData F θ) {T : ParametrizedSurface}
    (Q : StandardSphere T (1 + 2)) (A B : C) :
    open Classical in
    ∃ Φ : (⨁ x : SimpleClass C × SimpleClass C, F.R.mult x.1 x.2 ⊗[ℂ]
        ((𝟙_ C ⟶ tensorWord ([A] ++ [x.2.out])) ⊗[ℂ] (𝟙_ C ⟶ tensorWord [x.1.out, B, 𝟙_ C]))) →ₗ[ℂ]
          (𝟙_ C ⟶ tensorWord [A, B, 𝟙_ C]),
      Function.Bijective Φ ∧ ∀ x r u v, Φ (DirectSum.lof ℂ (SimpleClass C × SimpleClass C)
          (fun x => F.R.mult x.1 x.2 ⊗[ℂ] ((𝟙_ C ⟶ tensorWord ([A] ++ [x.2.out])) ⊗[ℂ]
            (𝟙_ C ⟶ tensorWord [x.1.out, B, 𝟙_ C]))) x (r ⊗ₜ (u ⊗ₜ v))) =
        (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ pairWord (D.pairing x.1 x.2 r) [A] [B, 𝟙_ C] := by
  classical
  obtain ⟨S, S', X, P, P', U, G, hlow, hup, hk, hk'⟩ := exists_fusion (n := 1) Q
  have hT : [A, B, 𝟙_ C] = List.ofFn fun k => ![A, B, 𝟙_ C] (Q.order.symm (Q.order k)) := by
    simp [List.ofFn_succ]
  have h (x : SimpleClass C × SimpleClass C) := D.exists_summand P P' U G Q hlow hup hk hk'
    (fun t => ![A, B, 𝟙_ C] (Q.order.symm t)) (fun s => ![A, x.2.out] (P.order.symm s))
    (fun s => ![x.1.out, B, 𝟙_ C] (P'.order.symm s)) x.1 x.2 A B (𝟙_ C)
    (exists_labels_fusion P P' U G Q (hk 0) (hk' 0) (hk' 1) A B (𝟙_ C) _ _)
    (by simp [List.ofFn_succ]) (by simp [List.ofFn_succ]) hT
  choose φ hφ using h
  have hb := F.glue_bijective G (fun t => ![A, B, 𝟙_ C] (Q.order.symm t))
  obtain ⟨Φ, hΦ, e⟩ := exists_bijective_sum (k := ℂ) (K := SimpleClass C × SimpleClass C)
    (R := fun x => F.R.mult x.1 x.2)
    (M := fun x => (𝟙_ C ⟶ tensorWord ([A] ++ [x.2.out])) ⊗[ℂ]
      (𝟙_ C ⟶ tensorWord [x.1.out, B, 𝟙_ C]))
    (N := fun x => (F.space X).obj (G.labels x.1.out x.2.out
      fun t => ![A, B, 𝟙_ C] (Q.order.symm t)))
    (P := (F.space T).obj fun t => ![A, B, 𝟙_ C] (Q.order.symm t))
    (fun x => F.glue G (fun t => ![A, B, 𝟙_ C] (Q.order.symm t)) x.1 x.2) (by convert hb) φ
    ((D.sphereIso Q _).trans
      (Linear.homCongr ℂ (Iso.refl _) (eqToIso (congrArg tensorWord hT.symm))))
  refine ⟨Φ, hΦ, fun x r u v => (e x r (u ⊗ₜ v)).trans ((hφ x r u v).symm.trans ?_).symm⟩
  exact congrArg (· ≫ eqToHom (congrArg tensorWord hT.symm)) (Category.id_comp _).symm

/-- **The multiplicities of the symmetric object are the pairings.** When a modular functor induces
on its labels the structure of a fusion category `C`, the multiplicities of `i ⊠ j` in its symmetric
object are all pairings of `j` and `i`, each once. -/
theorem RibbonData.bijective_pairing [RightRigidCategory C] [IsFusion ℂ C] (D : RibbonData F θ)
    (i j : SimpleClass C) : Function.Bijective (D.pairing i j) := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have h := bijective_pairSum ℂ (fun x : SimpleClass C × SimpleClass C => x.1.out)
    (fun x => x.2.out) (fun x => D.pairing x.1 x.2)
    (fun A B => by convert D.exists_contraction threeHoledStandard A B) i.out j.out
  exact bijective_of_bijective_pairSum ℂ (x := (i, j)) _ _ _ h (SimpleClass.id_out_ne_zero i)
    (SimpleClass.id_out_ne_zero j) (Labels.exists_eq_smul_id i) (Labels.exists_eq_smul_id j)
    fun y hy => by
      by_cases h1 : i = y.1
      · exact .inr (Labels.eq_zero_of_ne fun h2 => hy (Prod.ext h1.symm h2.symm))
      · exact .inl (Labels.eq_zero_of_ne h1)

end TensorCat.BakalovKirillov
