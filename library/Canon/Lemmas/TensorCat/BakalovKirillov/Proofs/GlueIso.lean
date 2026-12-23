/-
Gluing along one simple object and its dual for the modular functors of Bakalov and Kirillov.
-/
import Canon.Lemmas.TensorCat.BakalovKirillov.Proofs.Correspondence
import Canon.Lemmas.TensorCat.BakalovKirillov.Proofs.Summands
import Canon.Lemmas.TensorCat.Shadow.Caps

/-!
# Gluing along one simple object and its dual

A modular functor of Bakalov and Kirillov glues along pairs of simple objects with multiplicities.
If it induces a ribbon structure and the multiplicities are the pairings of the two objects, the
space of a glued surface is the sum over the simple objects `i` of the spaces with `i` and its dual
on the two glued circles.

## Main definitions

* `TensorCat.BakalovKirillov.glueIso`: the isomorphism onto this sum.

## Main results

* `TensorCat.BakalovKirillov.glue_eq`: every gluing is one along a simple object and its dual.
* `TensorCat.BakalovKirillov.glueIso_swap`: the exchange of the two glued circles.
-/

universe v u

open CategoryTheory MonoidalCategory
open BordismB BordismB.ParametrizedSurface
open BordismPresentation.ModularFunctor BordismPresentation.ModularFunctor.Labels
open scoped TensorProduct DirectSum

noncomputable section

namespace TensorCat.BakalovKirillov

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The pairing of the dual of `X` with `X`, turned to the other side, for an identification `d` of
this dual with `Y`. -/
theorem smul_eval_eq_turnCap (hθ : IsTwist θ) {X Y : C} (d : Xᘁ ≅ Y) {s : Xᘁ ⟶ Y} {t : X ⟶ Yᘁ}
    {c : ℂ} (hs : s = c • d.hom) (h : (s ⊗ₘ t) ≫ rightEval θ Y = ε_ X Xᘁ) :
    (c • t) ▷ Y ≫ ε_ Y Yᘁ = Shadow.turnCap θ (d.inv ▷ X ≫ ε_ X Xᘁ) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have h1 : d.inv ▷ X ≫ ε_ X Xᘁ = c • (Y ◁ t ≫ rightEval θ Y) := by
    rw [← h, hs, MonoidalCategory.tensorHom_def]
    simp [MonoidalLinear.smul_whiskerRight]
  have h2 := Shadow.turnCap_turnCap hθ (ε_ Y Yᘁ)
  have h3 : t ≫ θ.hom.app Yᘁ = θ.hom.app X ≫ t := θ.hom.naturality t
  rw [h1, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, ← h2]
  simp only [Shadow.turnCap, Linear.comp_smul]
  congr 1
  rw [← BraidedCategory.braiding_naturality_left_assoc, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, h3]
  rfl

variable {F : ModularFunctor C} {D : RibbonData F θ}
  (H : ∀ i j, Function.Bijective (D.pairing i j))

/-- The multiplicity of a simple object and its dual which gives the evaluation. -/
def dualMult (i : SimpleClass C) : F.R.mult i (SimpleClass.dual ℂ i) :=
  (LinearEquiv.ofBijective _ (H i (SimpleClass.dual ℂ i))).symm (pairing i)

/-- It gives the evaluation. -/
theorem pairing_dualMult (i : SimpleClass C) :
    D.pairing i (SimpleClass.dual ℂ i) (dualMult H i) = pairing i :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ (H i (SimpleClass.dual ℂ i))) _

include H in
/-- A simple object has multiplicities with its dual only. -/
theorem mult_eq_zero {i j : SimpleClass C} (h : j ≠ SimpleClass.dual ℂ i) (s : F.R.mult i j) :
    s = 0 :=
  (H i j).1 ((pairing_eq_zero h _).trans (map_zero _).symm)

/-- The multiplicities of a simple object and its dual are the multiples of one. -/
theorem mult_eq_smul (i : SimpleClass C) (s : F.R.mult i (SimpleClass.dual ℂ i)) :
    ∃ c : ℂ, s = c • dualMult H i := by
  obtain ⟨c, hc⟩ := exists_eq_smul_pairing (D.pairing i _ s)
  exact ⟨c, (H i _).1 (by rw [hc, map_smul, pairing_dualMult])⟩

/-- This one is not zero. -/
theorem dualMult_ne_zero (i : SimpleClass C) : dualMult H i ≠ 0 := fun h =>
  pairing_ne_zero i (by rw [← pairing_dualMult H, h, map_zero])

variable {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T) (l : T.index → C)

/-- Every gluing is one with a simple object and its dual. -/
theorem glue_eq {i j : SimpleClass C} (s : F.R.mult i j) (f : j.out ⟶ (i.out)ᘁ)
    (hf : f ▷ i.out ≫ ε_ i.out (i.out)ᘁ = D.pairing i j s)
    (x : (F.space S).obj (G.labels i.out j.out l)) :
    F.glue G l i j s x =
      summandMap F (dualMult H) G l i ((F.space S).map (pairMap G (𝟙 _) f (𝟙 l)) x) := by
  by_cases h : j = SimpleClass.dual ℂ i
  · subst h
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
    obtain ⟨c, rfl⟩ := exists_eq_smul_inv f
    obtain rfl : s = c • dualMult H i := (H i _).1 (by
      rw [← hf, map_smul, pairing_dualMult, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
      rfl)
    rw [space_pairMap_smul_snd, map_smul, map_smul, LinearMap.smul_apply, summandMap_apply,
      ← Functor.map_comp_apply, pairMap_comp, Iso.inv_hom_id, Category.comp_id, Category.comp_id,
      pairMap_id, Functor.map_id_apply]
  · rw [mult_eq_zero H h s, eq_zero_of_ne_dual h f, ← zero_smul ℂ (0 : j.out ⟶ (i.out)ᘁ),
      space_pairMap_smul_snd]
    simp

open Classical in
/-- The space of the glued surface is the sum of the summands. -/
theorem bijective_dualMult : Function.Bijective
    (DirectSum.toModule ℂ (SimpleClass C) ((F.space T).obj l)
      fun i => summandMap F (dualMult H) G l i) :=
  summandMap_bijective F (dualMult H) G l (fun _ _ => mult_eq_zero H) (mult_eq_smul H)
    (dualMult_ne_zero H)

open Classical in
/-- The space of the glued surface as the sum over the simple objects. -/
def glueIso : (F.space T).obj l ≃ₗ[ℂ]
    ⨁ i : SimpleClass C, (F.space S).obj (G.labels i.out (i.out)ᘁ l) :=
  (LinearEquiv.ofBijective _ (bijective_dualMult H G l)).symm

open Classical in
/-- The inclusion of a summand is the gluing map. -/
theorem glueIso_symm_lof (i : SimpleClass C) (x : (F.space S).obj (G.labels i.out (i.out)ᘁ l)) :
    (glueIso H G l).symm (DirectSum.lof ℂ _
      (fun i => (F.space S).obj (G.labels i.out (i.out)ᘁ l)) i x) =
        summandMap F (dualMult H) G l i x :=
  DirectSum.toModule_lof ..

/-- The component of a vector that is glued from this summand. -/
theorem glueIso_summandMap_self (i : SimpleClass C)
    (x : (F.space S).obj (G.labels i.out (i.out)ᘁ l)) :
    glueIso H G l (summandMap F (dualMult H) G l i x) i = x := by
  classical
  rw [← glueIso_symm_lof H, LinearEquiv.apply_symm_apply, DirectSum.lof_apply]

/-- The component of a vector that is glued from another summand. -/
theorem glueIso_summandMap_of_ne {i j : SimpleClass C} (h : j ≠ i)
    (x : (F.space S).obj (G.labels i.out (i.out)ᘁ l)) :
    glueIso H G l (summandMap F (dualMult H) G l i x) j = 0 := by
  classical
  rw [← glueIso_symm_lof H, LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of,
    DirectSum.of_eq_of_ne _ _ _ h]

/-- Vectors of the glued surface are sums of vectors that are glued from one summand. -/
theorem glue_induction {p : (F.space T).obj l → Prop} (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y)) (h : ∀ i x, p (summandMap F (dualMult H) G l i x))
    (x : (F.space T).obj l) : p x := by
  classical
  obtain ⟨y, rfl⟩ := (glueIso H G l).symm.surjective x
  induction y using DirectSum.induction_on with
  | zero => rwa [map_zero]
  | add y z hy hz => exact map_add (glueIso H G l).symm y z ▸ hadd _ _ hy hz
  | of i x =>
    rw [← DirectSum.lof_eq_of ℂ, glueIso_symm_lof H]
    exact h i x

open Classical in
/-- The isomorphism is natural in the labels. -/
theorem glueIso_natural {l l' : T.index → C} (η : l ⟶ l') (x : (F.space T).obj l)
    (i : SimpleClass C) :
    glueIso H G l' ((F.space T).map η x) i =
      (F.space S).map (G.labelsMap i.out (i.out)ᘁ η) (glueIso H G l x i) :=
  ofBijective_symm_apply (bijective_dualMult H G l) (bijective_dualMult H G l')
    (fun i => ((F.space S).map (G.labelsMap i.out (i.out)ᘁ η)).hom.hom)
    ((F.space T).map η).hom.hom (fun i x => (summandMap_natural F (dualMult H) G η i x).symm) x i

open Classical in
/-- A morphism glued from another one acts summand by summand. -/
theorem glueIso_map {S' T' : ParametrizedSurface} {a' b' : S'.index}
    (G' : Gluing S' a' b' T') (f : Morphism S S') (g : Morphism T T')
    (hf : S.surface.carrier ≃ₜ S'.surface.carrier) (hg : T.surface.carrier ≃ₜ T'.surface.carrier)
    (h1 : f.IsRepresentedBy hf) (h2 : g.IsRepresentedBy hg)
    (h3 : ∀ x ∈ S.body, hg (G.toFun x) = G'.toFun (hf x))
    (h4 : f.perm a = a') (h5 : f.perm b = b') (h6 : ∀ j, f.perm (G.keep j) = G'.keep (g.perm j))
    (h7 : g.weight = f.weight) (l : T'.index → C) (i : SimpleClass C)
    (hl : G.labels i.out (i.out)ᘁ (fun j => l (g.perm j)) =
      fun j => G'.labels i.out (i.out)ᘁ l (f.perm j))
    (x : (F.space T).obj fun j => l (g.perm j)) :
    glueIso H G' l (F.map g l x) i =
      F.map f _ ((F.space S).map (eqToHom hl) (glueIso H G _ x i)) := by
  have hl' (i : SimpleClass C) := LabelCore.labels_comp_perm G G' f g h4 h5 h6 i.out (i.out)ᘁ l
  exact ofBijective_symm_apply (bijective_dualMult H G _) (bijective_dualMult H G' l)
    (fun i => (F.map f (G'.labels i.out (i.out)ᘁ l)).toLinearMap ∘ₗ
      ((F.space S).map (eqToHom (hl' i))).hom.hom) (F.map g l).toLinearMap
    (fun i x => summandMap_map F (dualMult H) G G' f g hf hg h1 h2 h3 h4 h5 h6 h7 l i (hl' i) x) x i

open Classical in
/-- Gluing commutes with disjoint union. -/
theorem glueIso_union {S S' T X X' : ParametrizedSurface} {a b : S.index} (G : Gluing S a b S')
    (P : Union S T X) (P' : Union S' T X')
    (G' : Gluing X (P.indexEquiv.symm (.inl a)) (P.indexEquiv.symm (.inl b)) X')
    (h1 : ∀ x ∈ X.body, P'.homeo (G'.toFun x) = Sum.map G.toFun id (P.homeo x))
    (h2 : ∀ k, P.indexEquiv (G'.keep k) = Sum.map G.keep id (P'.indexEquiv k))
    (l : S'.index → C) (m : T.index → C) (i : SimpleClass C)
    (hl : G'.labels i.out (i.out)ᘁ (P'.labels l m) = P.labels (G.labels i.out (i.out)ᘁ l) m)
    (x : (F.space X').obj (P'.labels l m)) :
    F.unionIso P _ m ((F.space X).map (eqToHom hl) (glueIso H G' _ x i)) =
      TensorProduct.map
        (DirectSum.component ℂ (SimpleClass C)
            (fun i => (F.space S).obj (G.labels i.out (i.out)ᘁ l)) i ∘ₗ
          (glueIso H G l).toLinearMap)
        LinearMap.id (F.unionIso P' l m x) := by
  induction x using glue_induction H G' with
  | h0 => rw [map_zero, DirectSum.zero_apply, map_zero, map_zero, map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, DirectSum.add_apply, map_add, map_add, map_add, map_add, hx, hy]
  | h k z =>
    rw [summandMap_union F (dualMult H) G P P' G' h1 h2 l m k
      (labels_union G P P' G' h2 _ _ l m), ← LinearMap.comp_apply,
      ← TensorProduct.map_comp, LinearMap.id_comp]
    by_cases h : i = k
    · subst h
      have hc : (DirectSum.component ℂ (SimpleClass C)
          (fun i => (F.space S).obj (G.labels i.out (i.out)ᘁ l)) i ∘ₗ
          (glueIso H G l).toLinearMap) ∘ₗ summandMap F (dualMult H) G l i = LinearMap.id :=
        LinearMap.ext fun y => glueIso_summandMap_self H G l i y
      rw [hc, TensorProduct.map_id, LinearMap.id_apply, glueIso_summandMap_self H]
    · have hc : (DirectSum.component ℂ (SimpleClass C)
          (fun i => (F.space S).obj (G.labels i.out (i.out)ᘁ l)) i ∘ₗ
          (glueIso H G l).toLinearMap) ∘ₗ summandMap F (dualMult H) G l k = 0 :=
        LinearMap.ext fun y => glueIso_summandMap_of_ne H G l h y
      rw [hc, TensorProduct.map_zero_left, glueIso_summandMap_of_ne H _ _ h, map_zero, map_zero]
      rfl

/-- Two gluings at disjoint pairs of circles may be made in either order. -/
theorem glueIso_comm {S S₁ S₂ T : ParametrizedSurface} {a b c e : S.index} {c₁ e₁ : S₁.index}
    {a₂ b₂ : S₂.index} (G₁ : Gluing S a b S₁) (G₁₂ : Gluing S₁ c₁ e₁ T) (G₂ : Gluing S c e S₂)
    (G₂₁ : Gluing S₂ a₂ b₂ T) (h1 : G₁.keep c₁ = c) (h2 : G₁.keep e₁ = e) (h3 : G₂.keep a₂ = a)
    (h4 : G₂.keep b₂ = b) (h5 : ∀ k, G₁.keep (G₁₂.keep k) = G₂.keep (G₂₁.keep k))
    (h6 : ∀ x ∈ S.body, G₁₂.toFun (G₁.toFun x) = G₂₁.toFun (G₂.toFun x))
    (l : T.index → C) (i j : SimpleClass C)
    (hl : G₁.labels i.out (i.out)ᘁ (G₁₂.labels j.out (j.out)ᘁ l) =
      G₂.labels j.out (j.out)ᘁ (G₂₁.labels i.out (i.out)ᘁ l))
    (x : (F.space T).obj l) :
    (F.space S).map (eqToHom hl) (glueIso H G₁ _ (glueIso H G₁₂ l x j) i) =
      glueIso H G₂ _ (glueIso H G₂₁ l x i) j := by
  induction x using glue_induction H G₁₂ with
  | h0 => simp only [map_zero, DirectSum.zero_apply]
  | hadd x y hx hy => simp only [map_add, DirectSum.add_apply, hx, hy]
  | h j' y =>
    induction y using glue_induction H G₁ with
    | h0 => simp only [map_zero, DirectSum.zero_apply]
    | hadd x y hx hy => simp only [map_add, DirectSum.add_apply, hx, hy]
    | h i' z =>
      have hl' := LabelCore.labels_comm G₁ G₁₂ G₂ G₂₁ h1 h2 h3 h4 h5 i'.out (i'.out)ᘁ j'.out
        (j'.out)ᘁ l
      have key := summandMap_comm F (dualMult H) G₁ G₁₂ G₂ G₂₁ h1 h2 h3 h4 h5 h6 l i' j' hl' z
      by_cases hj : j = j'
      · subst hj
        by_cases hi : i = i'
        · subst hi
          rw [glueIso_summandMap_self H, glueIso_summandMap_self H, key,
            glueIso_summandMap_self H, glueIso_summandMap_self H]
        · rw [glueIso_summandMap_self H, glueIso_summandMap_of_ne H _ _ hi, key,
            glueIso_summandMap_of_ne H _ _ hi]
          simp only [map_zero, DirectSum.zero_apply]
      · rw [glueIso_summandMap_of_ne H _ _ hj, key]
        by_cases hi : i = i'
        · subst hi
          rw [glueIso_summandMap_self H, glueIso_summandMap_of_ne H _ _ hj]
          simp only [map_zero, DirectSum.zero_apply]
        · rw [glueIso_summandMap_of_ne H _ _ hi]
          simp only [map_zero, DirectSum.zero_apply]

/-- The summand of a simple object, with the two glued circles exchanged. -/
theorem summandMap_swap (hθ : IsRibbon θ) (G' : Gluing S b a T)
    (hG : ∀ x ∈ S.body, G'.toFun x = G.toFun x) (hG' : G'.keep = G.keep) (i : SimpleClass C)
    (f : i.out ⟶ ((SimpleClass.dual ℂ i).out)ᘁ)
    (hf : f ▷ (SimpleClass.dual ℂ i).out ≫ ε_ (SimpleClass.dual ℂ i).out _ =
      Shadow.turnCap θ (pairing i)) (x : (F.space S).obj (G.labels i.out (i.out)ᘁ l)) :
    summandMap F (dualMult H) G l i x = summandMap F (dualMult H) G' l (SimpleClass.dual ℂ i)
      ((F.space S).map (pairMap G f (dualOutIso i).hom (𝟙 l) ≫
        eqToHom (labels_swap G G' hG' _ _ l)) x) := by
  have hl := labels_swap G G' hG' i.out (SimpleClass.dual ℂ i).out l
  rw [summandMap_apply, ← F.glue_swap G G' hG hG' l i _ (dualMult H i) hl, glue_eq H G' l _ f (by
    rw [hf, D.pairing_swap hθ, pairing_dualMult]
    rfl), ← Functor.map_comp_apply, ← Functor.map_comp_apply,
    pairMap_swap G G' hG' f (𝟙 _) (𝟙 l) hl (labels_swap G G' hG' _ _ l), ← Category.assoc,
    pairMap_comp, Category.id_comp, Category.comp_id, Category.comp_id]

/-- The order of the glued circles does not matter. -/
theorem glueIso_swap (hθ : IsRibbon θ) (G' : Gluing S b a T)
    (hG : ∀ x ∈ S.body, G'.toFun x = G.toFun x) (hG' : G'.keep = G.keep)
    (l : T.index → C) (i j : SimpleClass C) (s : (i.out)ᘁ ≅ j.out) (t : i.out ≅ (j.out)ᘁ)
    (h : (s.hom ⊗ₘ t.hom) ≫ rightEval θ j.out = ε_ i.out (i.out)ᘁ)
    (η : G.labels i.out (i.out)ᘁ l ⟶ G'.labels j.out (j.out)ᘁ l)
    (ha : G.labels i.out (i.out)ᘁ l a = i.out) (ha' : (j.out)ᘁ = G'.labels j.out (j.out)ᘁ l a)
    (hb : G.labels i.out (i.out)ᘁ l b = (i.out)ᘁ) (hb' : j.out = G'.labels j.out (j.out)ᘁ l b)
    (hk : ∀ k, G.labels i.out (i.out)ᘁ l (G.keep k) = G'.labels j.out (j.out)ᘁ l (G.keep k))
    (h1 : η a = eqToHom ha ≫ t.hom ≫ eqToHom ha') (h2 : η b = eqToHom hb ≫ s.hom ≫ eqToHom hb')
    (h3 : ∀ k, η (G.keep k) = eqToHom (hk k)) (x : (F.space T).obj l) :
    glueIso H G' l x j = (F.space S).map η (glueIso H G l x i) := by
  obtain rfl : j = SimpleClass.dual ℂ i := by
    by_contra hj
    exact SimpleClass.id_out_ne_zero j
      (by rw [← s.inv_hom_id, eq_zero_of_ne_dual hj s.inv, Limits.zero_comp])
  induction x using glue_induction H G with
  | h0 => simp only [map_zero, DirectSum.zero_apply]
  | hadd x y hx hy => simp only [map_add, DirectSum.add_apply, hx, hy]
  | h k y =>
    by_cases hi : i = k
    · subst hi
      obtain ⟨c, hc⟩ := exists_eq_smul_id _ ((dualOutIso i).inv ≫ s.hom)
      have hs : s.hom = c • (dualOutIso i).hom := by
        simpa using congrArg ((dualOutIso i).hom ≫ ·) hc
      have hη : η = pairMap G t.hom s.hom (𝟙 l) ≫ eqToHom (labels_swap G G' hG' _ _ l) :=
        labels_hom_ext (G := G) (fun k => by simp [h3, pairMap_keep])
          (by simp [h1, pairMap_fst]) (by simp [h2, pairMap_snd])
      rw [glueIso_summandMap_self, summandMap_swap H G l hθ G' hG hG' i (c • t.hom)
        (smul_eval_eq_turnCap hθ.1 (dualOutIso i) hs h), glueIso_summandMap_self, hη, hs,
        Functor.map_comp_apply, Functor.map_comp_apply, space_pairMap_smul_fst,
        space_pairMap_smul_snd]
    · obtain ⟨f, hf⟩ := exists_whiskerRight_evaluation (Shadow.turnCap θ (pairing k))
      rw [glueIso_summandMap_of_ne H G l hi, summandMap_swap H G l hθ G' hG hG' k f hf,
        glueIso_summandMap_of_ne H G' l ((SimpleClass.dual_involutive ℂ).injective.ne hi), map_zero]

end TensorCat.BakalovKirillov
