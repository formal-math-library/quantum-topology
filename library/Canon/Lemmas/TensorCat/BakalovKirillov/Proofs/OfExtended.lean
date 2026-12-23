/-
The modular functor of Bakalov and Kirillov of a modular functor extended by a ribbon category.
-/
import Canon.Lemmas.TensorCat.BakalovKirillov.Proofs.Correspondence
import Canon.Lemmas.TensorCat.BakalovKirillov.Proofs.GlueSummand
import Canon.Lemmas.TensorCat.BakalovKirillov.Proofs.GraphSum
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.FusionMoves

/-!
# From extended modular functors to those of Bakalov and Kirillov

The symmetric object of a ribbon category has the pairings `j ⊗ i ⟶ 𝟙` as multiplicities of
`i ⊠ j`.  Gluing along it is the gluing of an extended modular functor, with `j` mapped to the dual
of `i` by the pairing.

## Main definitions

* `TensorCat.BakalovKirillov.pairingObject`: the symmetric object of pairings.
* `TensorCat.BakalovKirillov.modularFunctor τ`: the modular functor of Bakalov and Kirillov.
* `TensorCat.BakalovKirillov.ribbonData τ`: it induces the ribbon structure of `C`.

## Main results

* `TensorCat.ExtendedModularFunctor.exists_corresponds`: it corresponds to the given one.
-/

universe v u

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory
open BordismB BordismB.ParametrizedSurface
open BordismPresentation.ModularFunctor BordismPresentation.ModularFunctor.Labels
open BordismPresentation.ModularFunctor.LabelCore (labels_comp_perm labels_comm)
open scoped TensorProduct DirectSum

noncomputable section

namespace TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

namespace BakalovKirillov

omit [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] in
/-- Commuting morphisms of labels act alike. -/
theorem map_square {ι : Type} (F : (ι → C) ⥤ FGModuleCat.{0} ℂ) {l m m' n : ι → C} {φ : l ⟶ m}
    {ψ : m ⟶ n} {φ' : l ⟶ m'} {ψ' : m' ⟶ n} (h : φ ≫ ψ = φ' ≫ ψ') (x : F.obj l) :
    F.map ψ (F.map φ x) = F.map ψ' (F.map φ' x) := by
  rw [← Functor.map_comp_apply, h, Functor.map_comp_apply]

/-- The **symmetric object of pairings**: the multiplicities of `i ⊠ j` are the pairings of `j` and
`i`, and the factors are exchanged by the twist and the braiding. -/
def pairingObject {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) : SymmetricObject C where
  mult i j := ModuleCat.of ℂ (j.out ⊗ i.out ⟶ 𝟙_ C)
  swap i j :=
    { toFun := Shadow.turnCap θ
      invFun := Shadow.turnCap θ
      left_inv := Shadow.turnCap_turnCap hθ
      right_inv := Shadow.turnCap_turnCap hθ
      map_add' := fun e e' => by simp [Shadow.turnCap]
      map_smul' := fun z e => by simp [Shadow.turnCap] }
  swap_swap _ _ := Shadow.turnCap_turnCap hθ

variable [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

section Glue

variable {θ : 𝟭 C ≅ 𝟭 C} {hθ : IsRibbon θ} {hC : IsSemisimple C ∧ Finite (SimpleClass C)}
  (τ : ExtendedModularFunctor C θ hθ hC) {S T : ParametrizedSurface} {a b : S.index}
  (G : Gluing S a b T) (l : T.index → C)

/-- The gluing of `τ` along a pairing of the labels `j` and `i` of the glued circles. -/
def glueAlong (i j : SimpleClass C) : (j.out ⊗ i.out ⟶ 𝟙_ C) →ₗ[ℂ]
    (τ.space S).obj (G.labels i.out j.out l) →ₗ[ℂ] (τ.space T).obj l :=
  LinearMap.mk₂ ℂ (fun e x => τ.glueSummand G l i
      ((τ.space S).map (pairMap G (𝟙 i.out) (dualHom i.out j.out e) (𝟙 l)) x))
    (fun e e' x => by rw [map_add, space_pairMap_add_snd G τ.surfaceFunctor, map_add])
    (fun z e x => by rw [map_smul, space_pairMap_smul_snd G τ.surfaceFunctor, map_smul])
    (fun e x y => by rw [map_add, map_add]) (fun z e x => by rw [map_smul, map_smul])

/-- Its values. -/
theorem glueAlong_apply (i j : SimpleClass C) (e : j.out ⊗ i.out ⟶ 𝟙_ C)
    (x : (τ.space S).obj (G.labels i.out j.out l)) :
    glueAlong τ G l i j e x = τ.glueSummand G l i
      ((τ.space S).map (pairMap G (𝟙 i.out) (dualHom i.out j.out e) (𝟙 l)) x) :=
  rfl

variable [IsFusion ℂ C]

omit [BraidedCategory C] in
/-- A pairing of simple objects which is not zero identifies one with the dual of the other. -/
theorem exists_iso_dualHom (i j : SimpleClass C) {e : j.out ⊗ i.out ⟶ 𝟙_ C} (he : e ≠ 0) :
    ∃ s : j.out ≅ (i.out)ᘁ, s.hom = dualHom i.out j.out e := by
  have := IsMultitensor.simple_of_exactPairing ℂ i.out ((i.out)ᘁ : C)
  let := IsLocallyFinite.toAbelian ℂ C
  have := isIso_of_hom_simple ((dualHom i.out j.out).map_ne_zero_iff.2 he)
  exact ⟨asIso (dualHom i.out j.out e), rfl⟩

/-- Gluing along the pairing of a simple object and its dual is the inclusion of a summand. -/
theorem glueAlong_pairing (i : SimpleClass C)
    (y : (τ.space S).obj (G.labels i.out (i.out)ᘁ l)) :
    glueAlong τ G l i (SimpleClass.dual ℂ i) (pairing i)
      (sndEquiv G τ.surfaceFunctor i.out (dualOutIso i) l y) = τ.glueSummand G l i y := by
  rw [glueAlong_apply, pairing, dualHom_whiskerRight]
  exact congrArg _ ((sndEquiv G τ.surfaceFunctor i.out (dualOutIso i) l).symm_apply_apply y)

/-- **The gluings along the pairings form an isomorphism.** -/
theorem bijective_glueAlong :
    open Classical in
    Function.Bijective (DirectSum.toModule ℂ (SimpleClass C × SimpleClass C) ((τ.space T).obj l)
      fun p => TensorProduct.lift (glueAlong τ G l p.1 p.2)) := by
  classical
  refine (bijective_toModule_graph_iff (σ := SimpleClass.dual ℂ)
    (R := fun p : SimpleClass C × SimpleClass C => (p.2.out ⊗ p.1.out ⟶ 𝟙_ C))
    (V := fun p => (τ.space S).obj (G.labels p.1.out p.2.out l))
    (fun i => sndEquiv G τ.surfaceFunctor i.out (dualOutIso i) l) pairing
    (fun _ => pairing_eq_zero) (fun _ => exists_eq_smul_pairing) pairing_ne_zero
    fun p => glueAlong τ G l p.1 p.2).1 ?_
  have h : DirectSum.toModule ℂ (SimpleClass C) ((τ.space T).obj l) (fun i =>
      glueAlong τ G l i (SimpleClass.dual ℂ i) (pairing i) ∘ₗ
        (sndEquiv G τ.surfaceFunctor i.out (dualOutIso i) l).toLinearMap) =
      (τ.glueIso G l).symm.toLinearMap :=
    DirectSum.linearMap_ext ℂ fun i => LinearMap.ext fun y => by
      rw [LinearMap.comp_apply, DirectSum.toModule_lof]
      exact glueAlong_pairing τ G l i y
  rw [h]
  exact (τ.glueIso G l).symm.bijective

omit [IsFusion ℂ C] in
/-- Gluing along a pairing is natural in the other labels. -/
theorem glueAlong_natural {l l' : T.index → C} (η : l ⟶ l') (i j : SimpleClass C)
    (e : j.out ⊗ i.out ⟶ 𝟙_ C) (x : (τ.space S).obj (G.labels i.out j.out l)) :
    glueAlong τ G l' i j e ((τ.space S).map (G.labelsMap i.out j.out η) x) =
      (τ.space T).map η (glueAlong τ G l i j e x) := by
  rw [glueAlong_apply, glueAlong_apply, τ.map_glueSummand]
  refine congrArg _ (map_square _ ?_ x)
  rw [labelsMap_eq_pairMap, labelsMap_eq_pairMap, pairMap_comp, pairMap_comp]
  simp

/-- The exchange of the two circles turns the pairing. -/
theorem glueAlong_swap (G' : Gluing S b a T) (hx : ∀ x ∈ S.body, G'.toFun x = G.toFun x)
    (hkeep : G'.keep = G.keep) (i j : SimpleClass C) (e : j.out ⊗ i.out ⟶ 𝟙_ C)
    (hl : G.labels i.out j.out l = G'.labels j.out i.out l)
    (x : (τ.space S).obj (G.labels i.out j.out l)) :
    glueAlong τ G' l j i (Shadow.turnCap θ e) ((τ.space S).map (eqToHom hl) x) =
      glueAlong τ G l i j e x := by
  by_cases he : e = 0
  · subst he
    have h : Shadow.turnCap θ (0 : j.out ⊗ i.out ⟶ 𝟙_ C) = 0 := by simp [Shadow.turnCap]
    rw [h, map_zero, map_zero]
    rfl
  obtain ⟨s, hs⟩ := exists_iso_dualHom i j he
  obtain ⟨t, ht⟩ := exists_iso_dualHom j i (e := Shadow.turnCap θ e) fun h => he (by
    rw [← Shadow.turnCap_turnCap hθ.1 e, h]
    simp [Shadow.turnCap])
  have hst : (s.inv ⊗ₘ t.hom) ≫ rightEval θ j.out = ε_ i.out (i.out)ᘁ := by
    have h1 : (t.hom ⊗ₘ s.inv) ≫ ε_ j.out (j.out)ᘁ =
        Shadow.turnCap θ ((s.inv ⊗ₘ 𝟙 i.out) ≫ e) := by
      rw [← turnCap_comp, tensorHom_def', Category.assoc, ht, whiskerRight_dualHom, id_tensorHom]
    refine (turnCap_comp θ _ _ _).trans ?_
    rw [h1, Shadow.turnCap_turnCap hθ.1, tensorHom_id, ← whiskerRight_dualHom e, ← hs,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  rw [glueAlong_apply, glueAlong_apply, ← ht, ← hs,
    ← τ.glueSummand_swap G G' hx hkeep l i j s.symm t hst fun X Y => labels_swap G G' hkeep X Y l]
  refine congrArg _ (map_square _ ?_ x)
  have h : pairMap G (𝟙 i.out) s.hom (𝟙 l) ≫ pairMap G (𝟙 i.out) s.symm.hom (𝟙 l) = 𝟙 _ := by
    rw [pairMap_comp, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id, Category.comp_id, pairMap_id]
  rw [reassoc_of% h]

end Glue

section Laws

variable {θ : 𝟭 C ≅ 𝟭 C} {hθ : IsRibbon θ} {hC : IsSemisimple C ∧ Finite (SimpleClass C)}
  (τ : ExtendedModularFunctor C θ hθ hC)

/-- A morphism glued from another one commutes with gluing along a pairing. -/
theorem map_glueAlong {S T S' T' : ParametrizedSurface} {a b : S.index} {a' b' : S'.index}
    (G : Gluing S a b T) (G' : Gluing S' a' b' T') (f : Morphism S S') (g : Morphism T T')
    (hf : S.surface.carrier ≃ₜ S'.surface.carrier) (hg : T.surface.carrier ≃ₜ T'.surface.carrier)
    (h1 : f.IsRepresentedBy hf) (h2 : g.IsRepresentedBy hg)
    (h3 : ∀ x ∈ S.body, hg (G.toFun x) = G'.toFun (hf x))
    (ha : f.perm a = a') (hb : f.perm b = b') (hk : ∀ j, f.perm (G.keep j) = G'.keep (g.perm j))
    (hw : g.weight = f.weight) (l : T'.index → C) (i j : SimpleClass C)
    (e : j.out ⊗ i.out ⟶ 𝟙_ C)
    (hl : G.labels i.out j.out (fun k => l (g.perm k)) =
      fun k => G'.labels i.out j.out l (f.perm k))
    (x : (τ.space S).obj (G.labels i.out j.out fun k => l (g.perm k))) :
    τ.map g l (glueAlong τ G _ i j e x) =
      glueAlong τ G' l i j e (τ.map f _ ((τ.space S).map (eqToHom hl) x)) := by
  rw [glueAlong_apply, glueAlong_apply, τ.map_glueSummand_of_glued G G' f g hf hg h1 h2 h3 ha hb hk
    hw l i (labels_comp_perm G G' f g ha hb hk _ _ l), ← τ.map_natural]
  refine congrArg (fun y => τ.glueSummand G' l i (τ.map f _ y)) (map_square _ ?_ x)
  exact pairMap_perm G G' ha hb hk _ _ (𝟙 l) hl _

/-- Two gluings at disjoint pairs of circles may be made in either order. -/
theorem glueAlong_comm {S S₁ S₂ T : ParametrizedSurface} {a b c d : S.index} {c₁ d₁ : S₁.index}
    {a₂ b₂ : S₂.index} (G₁ : Gluing S a b S₁) (G₁₂ : Gluing S₁ c₁ d₁ T) (G₂ : Gluing S c d S₂)
    (G₂₁ : Gluing S₂ a₂ b₂ T) (hc : G₁.keep c₁ = c) (hd : G₁.keep d₁ = d) (ha : G₂.keep a₂ = a)
    (hb : G₂.keep b₂ = b) (hk : ∀ k, G₁.keep (G₁₂.keep k) = G₂.keep (G₂₁.keep k))
    (hx : ∀ x ∈ S.body, G₁₂.toFun (G₁.toFun x) = G₂₁.toFun (G₂.toFun x))
    (l : T.index → C) (i j i' j' : SimpleClass C) (e : j.out ⊗ i.out ⟶ 𝟙_ C)
    (e' : j'.out ⊗ i'.out ⟶ 𝟙_ C)
    (hl : G₁.labels i.out j.out (G₁₂.labels i'.out j'.out l) =
      G₂.labels i'.out j'.out (G₂₁.labels i.out j.out l))
    (x : (τ.space S).obj (G₁.labels i.out j.out (G₁₂.labels i'.out j'.out l))) :
    glueAlong τ G₁₂ l i' j' e' (glueAlong τ G₁ _ i j e x) =
      glueAlong τ G₂₁ l i j e (glueAlong τ G₂ _ i' j' e' ((τ.space S).map (eqToHom hl) x)) := by
  rw [glueAlong_apply, glueAlong_apply, glueAlong_apply, glueAlong_apply, τ.map_glueSummand,
    τ.map_glueSummand, τ.glueSummand_comm G₁ G₁₂ G₂ G₂₁ hc hd ha hb hk hx l i i'
      (labels_comm G₁ G₁₂ G₂ G₂₁ hc hd ha hb hk _ _ _ _ l)]
  refine congrArg (fun y => τ.glueSummand G₂₁ l i (τ.glueSummand G₂ _ i' y)) ?_
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
    ← Functor.map_comp_apply]
  refine congrArg (fun φ => (τ.space S).map φ x) ?_
  rw [labelsMap_eq_pairMap, labelsMap_eq_pairMap, ← Category.assoc, pairMap_comp, pairMap_comp]
  simpa using pairMap_comm G₁ G₁₂ G₂ G₂₁ hc hd ha hb hk _ _ _ _ (𝟙 l) hl _

/-- Gluing along a pairing commutes with disjoint union. -/
theorem unionIso_glueAlong {S S' T X X' : ParametrizedSurface} {a b : S.index}
    (G : Gluing S a b S') (P : Union S T X) (P' : Union S' T X')
    (G' : Gluing X (P.indexEquiv.symm (.inl a)) (P.indexEquiv.symm (.inl b)) X')
    (h1 : ∀ x ∈ X.body, P'.homeo (G'.toFun x) = Sum.map G.toFun id (P.homeo x))
    (h2 : ∀ k, P.indexEquiv (G'.keep k) = Sum.map G.keep id (P'.indexEquiv k))
    (l : S'.index → C) (m : T.index → C) (i j : SimpleClass C) (e : j.out ⊗ i.out ⟶ 𝟙_ C)
    (hl : G'.labels i.out j.out (P'.labels l m) = P.labels (G.labels i.out j.out l) m)
    (x : (τ.space X).obj (G'.labels i.out j.out (P'.labels l m))) :
    τ.unionIso P' l m (glueAlong τ G' _ i j e x) =
      TensorProduct.map (glueAlong τ G l i j e) LinearMap.id
        (τ.unionIso P _ m ((τ.space X).map (eqToHom hl) x)) := by
  have hl' := fun X Y : C => labels_union G P P' G' h2 X Y l m
  have h := τ.unionIso_natural P (pairMap G (𝟙 i.out) (dualHom i.out j.out e) (𝟙 l)) (𝟙 m)
    ((τ.space X).map (eqToHom hl) x)
  rw [(τ.space T).map_id] at h
  refine Eq.trans ?_ (LinearMap.congr_fun (TensorProduct.map_comp (τ.glueSummand G l i)
    LinearMap.id ((τ.space S).map (pairMap G (𝟙 i.out) (dualHom i.out j.out e) (𝟙 l))).hom.hom
    LinearMap.id) (τ.unionIso P _ m ((τ.space X).map (eqToHom hl) x))).symm
  refine Eq.trans ?_ (congrArg (TensorProduct.map (τ.glueSummand G l i) LinearMap.id) h)
  rw [glueAlong_apply, τ.unionIso_glueSummand G P P' G' h1 h2 l m i fun _ => hl' _ _]
  refine congrArg (fun y => TensorProduct.map (τ.glueSummand G l i) LinearMap.id
    (τ.unionIso P _ m y)) (map_square _ ?_ x)
  rw [← unionMap_id P']
  exact pairMap_union G P P' G' h2 _ _ (𝟙 l) (𝟙 m) hl _

/-- **The modular functor of Bakalov and Kirillov of an extended modular functor**: the spaces of
surfaces are the same, and circles are glued along the pairings of simple objects. -/
def modularFunctor [IsFusion ℂ C] : ModularFunctor C where
  toSurfaceFunctor := τ.surfaceFunctor
  R := pairingObject hθ.1
  glue G l i j := glueAlong τ G l i j
  glue_bijective G l := bijective_glueAlong τ G l
  glue_natural G _ _ η i j e x := glueAlong_natural τ G η i j e x
  glue_map := map_glueAlong τ
  glue_swap G G' hx hkeep l i j e hl x := glueAlong_swap τ G l G' hx hkeep i j e hl x
  glue_comm := glueAlong_comm τ
  glue_union := unionIso_glueAlong τ
  finrank_sphere P l := by
    have h : tensorWord (List.ofFn fun k : Fin 0 => l (P.order k)) = 𝟙_ C :=
      congrArg tensorWord List.ofFn_zero
    have e : ℂ ≃ₗ[ℂ] End (𝟙_ C) :=
      LinearEquiv.ofBijective (Algebra.linearMap ℂ (End (𝟙_ C))) (IsFusion.unit_end (k := ℂ))
    refine (τ.sphereIso P l).finrank_eq.trans ?_
    rw [h]
    exact e.finrank_eq.symm.trans (Module.finrank_self ℂ)

/-- Gluing two standard spheres along a pairing is the contraction by it. -/
theorem sphereIso_glueAlong {S S' X T : ParametrizedSurface} {n m : ℕ}
    (P : StandardSphere S (n + 1)) (P' : StandardSphere S' (m + 1)) (U : Union S S' X)
    (G : Gluing X (U.indexEquiv.symm (.inr (P'.order 0)))
      (U.indexEquiv.symm (.inl (P.order (Fin.last n)))) T)
    (Q : StandardSphere T (n + m))
    (h1 : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.lower ∪ Sum.inr '' P'.lower) ∩ X.body) ⊆ Q.lower)
    (h2 : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.upper ∪ Sum.inr '' P'.upper) ∩ X.body) ⊆ Q.upper)
    (h3 : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.castAdd m k))) = .inl (P.order k.castSucc))
    (h4 : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.natAdd n k))) = .inr (P'.order k.succ))
    (l : T.index → C) (lS : S.index → C) (lS' : S'.index → C) (i j : SimpleClass C)
    (e : j.out ⊗ i.out ⟶ 𝟙_ C) (A B : List C) (hl : U.labels lS lS' = G.labels i.out j.out l)
    (hS : A ++ [j.out] = List.ofFn fun k => lS (P.order k))
    (hS' : i.out :: B = List.ofFn fun k => lS' (P'.order k))
    (hT : A ++ B = List.ofFn fun k => l (Q.order k))
    (u : 𝟙_ C ⟶ tensorWord (A ++ [j.out])) (v : 𝟙_ C ⟶ tensorWord (i.out :: B)) :
    τ.sphereIso Q l (glueAlong τ G l i j e ((τ.space X).map (eqToHom hl)
      ((τ.unionIso U lS lS').symm
        ((τ.sphereIso P lS).symm (u ≫ eqToHom (congrArg tensorWord hS)) ⊗ₜ[ℂ]
          (τ.sphereIso P' lS').symm (v ≫ eqToHom (congrArg tensorWord hS')))))) =
      (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ pairWord e A B ≫ eqToHom (congrArg tensorWord hT) := by
  let ψ := eqToHom hl ≫ pairMap G (𝟙 i.out) (dualHom i.out j.out e) (𝟙 l)
  let lS₂ : S.index → C := fun s => G.labels i.out (i.out)ᘁ l (U.indexEquiv.symm (.inl s))
  let lS'₂ : S'.index → C := fun s => G.labels i.out (i.out)ᘁ l (U.indexEquiv.symm (.inr s))
  have hl₂ : U.labels lS₂ lS'₂ = G.labels i.out (i.out)ᘁ l := funext fun k => by
    rcases union_cases U k with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [labels_inl]
    · rw [labels_inr]
  let η : lS ⟶ lS₂ := fun s =>
    eqToHom (labels_inl U lS lS' s).symm ≫ ψ (U.indexEquiv.symm (.inl s))
  let ξ : lS' ⟶ lS'₂ := fun s =>
    eqToHom (labels_inr U lS lS' s).symm ≫ ψ (U.indexEquiv.symm (.inr s))
  have hψ : U.labelsMap η ξ ≫ eqToHom hl₂ = ψ := funext fun k => by
    rw [Pi.comp_apply, Functor.eqToHom_proj]
    rcases union_cases U k with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [unionMap_of_inl U η ξ (Equiv.apply_symm_apply _ _)]
      simp [η]
    · rw [unionMap_of_inr U η ξ (Equiv.apply_symm_apply _ _)]
      simp [ξ]
  have hη : ∀ k, Arrow.mk (𝟙 (l (Q.order (Fin.castAdd m k)))) = Arrow.mk (η (P.order k.castSucc)) :=
    fun k => by
      simp only [η, ψ, arrow_mk_left, Pi.comp_apply, Functor.eqToHom_proj]
      rw [pairMap_of_keep G _ _ _ (U.indexEquiv.eq_symm_apply.2 (h3 k)), Pi.id_apply]
      simp only [Category.id_comp, eqToHom_trans]
      exact (arrow_mk_eqToHom _ ((congrArg _ (U.indexEquiv.eq_symm_apply.2 (h3 k)).symm).trans
        (labels_keep G _ _ l _))).symm
  have hξ : ∀ k, Arrow.mk (𝟙 (l (Q.order (Fin.natAdd n k)))) = Arrow.mk (ξ (P'.order k.succ)) :=
    fun k => by
      simp only [ξ, ψ, arrow_mk_left, Pi.comp_apply, Functor.eqToHom_proj]
      rw [pairMap_of_keep G _ _ _ (U.indexEquiv.eq_symm_apply.2 (h4 k)), Pi.id_apply]
      simp only [Category.id_comp, eqToHom_trans]
      exact (arrow_mk_eqToHom _ ((congrArg _ (U.indexEquiv.eq_symm_apply.2 (h4 k)).symm).trans
        (labels_keep G _ _ l _))).symm
  have hy : Arrow.mk (η (P.order (Fin.last n))) = Arrow.mk (dualHom i.out j.out e) := by
    simp only [η, ψ, arrow_mk_left, Pi.comp_apply, Functor.eqToHom_proj, pairMap_snd]
    simp
  have hx : Arrow.mk (ξ (P'.order 0)) = Arrow.mk (𝟙 i.out) := by
    simp only [ξ, ψ, Pi.comp_apply, Functor.eqToHom_proj, pairMap_fst, Category.id_comp,
      eqToHom_trans]
    exact arrow_mk_eqToHom _
      ((labels_inr U lS lS' _).symm.trans ((congrFun hl _).trans (labels_fst G _ _ l)))
  obtain ⟨A', B', hgS, hgS', hgT, u', v', hu, hv, hnat⟩ :=
    exists_contractPair_natural (fun k => η (P.order k)) (fun k => ξ (P'.order k))
      (fun k => 𝟙 (l (Q.order k))) hη hξ (dualHom i.out j.out e) (𝟙 i.out) hy hx e
      (ε_ i.out (i.out)ᘁ) (by rw [tensorHom_id, whiskerRight_dualHom]) hS hS' hT u v
  rw [tensorWordMap_id, Category.comp_id, contractPair_eval] at hnat
  rw [pairWord_eq_contractPair, hnat,
    ← τ.ribbonData.fusion P P' U G Q h1 h2 h3 h4 l lS₂ lS'₂ i A' B' hl₂ hgS hgS' hgT u' v',
    glueAlong_apply, map_square _ hψ.symm, ← hu, ← hv]
  refine congrArg (fun y => τ.sphereIso Q l (τ.glueSummand G l i ((τ.space X).map (eqToHom hl₂) y)))
    ?_
  rw [LinearEquiv.eq_symm_apply, τ.unionIso_natural, LinearEquiv.apply_symm_apply,
    TensorProduct.map_tmul]
  refine congrArg₂ (· ⊗ₜ[ℂ] ·) ?_ ?_
  · rw [LinearEquiv.eq_symm_apply]
    refine (τ.sphereIso_natural P η _).trans ?_
    rw [LinearEquiv.apply_symm_apply]
  · rw [LinearEquiv.eq_symm_apply]
    refine (τ.sphereIso_natural P' ξ _).trans ?_
    rw [LinearEquiv.apply_symm_apply]

/-- **An extended modular functor induces the ribbon structure of its category.** -/
def ribbonData [IsFusion ℂ C] : RibbonData (modularFunctor τ) θ where
  sphereIso P l := τ.sphereIso P l
  sphereIso_natural P _ _ η x := τ.sphereIso_natural P η x
  sphereIso_map := τ.sphereIso_map
  twist := τ.ribbonData.twist
  braiding := τ.ribbonData.braiding
  pairing _ _ := LinearMap.id
  fusion := sphereIso_glueAlong τ

end Laws

end BakalovKirillov

open BakalovKirillov in
/-- **Every modular functor extended by `C` corresponds to one of Bakalov and Kirillov.** -/
theorem ExtendedModularFunctor.exists_corresponds [RightRigidCategory C] [IsFusion ℂ C]
    {θ : 𝟭 C ≅ 𝟭 C} {hθ : IsRibbon θ} {hC : IsSemisimple C ∧ Finite (SimpleClass C)}
    (τ : ExtendedModularFunctor C θ hθ hC) : ∃ F φ, Corresponds τ F φ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  refine ⟨⟨modularFunctor τ, BakalovKirillov.ribbonData τ⟩, SurfaceIso.refl _, fun _ _ _ => rfl, ?_⟩
  intro S T a b G l i j r s hs x
  obtain rfl : dualHom i.out j.out r = s := by
    rw [← dualHom_whiskerRight s]
    exact congrArg _ hs.symm
  rfl

end TensorCat
