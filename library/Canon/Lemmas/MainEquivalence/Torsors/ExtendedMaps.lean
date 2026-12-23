import Canon.Lemmas.ClassicalLanglands.TorsorDesc.Product
import Canon.Lemmas.MainEquivalence.Push.EquivariantMaps

/-!
# Maps of torsors extend with their translations

Let `V` be a part of `Y` on which there is a map `θ` from a torsor `P` to a torsor `P₀`. For a point
`x` of `P` and a point `z` of `P₀` there is an element `γ (x, z)` of the group that moves `z` to
`θ (x)`. If the function `γ` on the pairs of points extends from `V` to `Y`, so does `θ`.

## Main result

* `AlgebraicGeometry.SchemeTorsor.exists_extendedTranslation`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G V Y Y' Y₀ : Over B} [GrpObj G] {P : SchemeTorsor G Y}
  {P₀ : SchemeTorsor G Y₀} {Q : SchemeTorsor G Y'} {v : V ⟶ Y} {w : Y ⟶ Y₀} {y : Y' ⟶ Y}

/-- **Maps of torsors extend with their translations**, also after a change `y` of the base. -/
theorem exists_mapOver_of_translation (θ : MapOver (v ≫ w) (P.pullback v) P₀) (m : MapOver y Q P)
    (hd : ∀ {Z : Over B} (q : Z ⟶ Y') [Flat q.left] {a b : Z ⟶ P₀.tot},
      a ≫ P₀.proj = b ≫ P₀.proj → (∀ {W : Over B} (z : W ⟶ Z) (x : W ⟶ V),
        z ≫ q ≫ y = x ≫ v → z ≫ a = z ≫ b) → a = b)
    (γ : ((P.prod (P₀.pullback w)).pullback y).tot ⟶ G)
    (hγ : ∀ {W : Over B} (z : W ⟶ ((P.prod (P₀.pullback w)).pullback y).tot)
      (x : W ⟶ (P.pullback v).tot), z ≫ pullbackFst _ y ≫ P.prodFst _ = x ≫ P.pullbackFst v →
        z ≫ lift (pullbackFst _ y ≫ P.prodSnd _ ≫ P₀.pullbackFst w) γ ≫ P₀.act = x ≫ θ.hom) :
    ∃ θ' : MapOver (y ≫ w) Q P₀, ∀ {W : Over B} (z : W ⟶ Q.tot) (x : W ⟶ (P.pullback v).tot),
      z ≫ m.hom = x ≫ P.pullbackFst v → z ≫ θ'.hom = x ≫ θ.hom := by
  let T := P.prod (P₀.pullback w)
  let E := T.pullback y
  let e : E.tot ⟶ T.tot := T.pullbackFst y
  let x₀ : E.tot ⟶ P₀.tot := e ≫ P.prodSnd _ ≫ P₀.pullbackFst w
  let h : E.tot ⟶ P₀.tot := lift x₀ γ ≫ P₀.act
  have he : (e ≫ P.prodFst _) ≫ P.proj = E.proj ≫ y := by
    rw [Category.assoc]
    exact T.pullbackFst_proj y
  have hx₀ : x₀ ≫ P₀.proj = E.proj ≫ y ≫ w := by
    rw [← Category.assoc E.proj, ← he]
    simp only [x₀, Category.assoc, P₀.pullbackFst_proj]
    rw [← reassoc_of% (P.isPullback_prodFst (P₀.pullback w)).w]
  let t : E.tot ⟶ Q.tot := m.isPullback.lift (e ≫ P.prodFst _) E.proj he
  have ht₁ : t ≫ m.hom = e ≫ P.prodFst _ := m.isPullback.lift_fst _ _ he
  have ht₂ : t ≫ Q.proj = E.proj := m.isPullback.lift_snd _ _ he
  have hh₀ : h ≫ P₀.proj = E.proj ≫ y ≫ w := by
    rw [Category.assoc, P₀.act_proj, lift_fst_assoc, hx₀]
  have hae : E.act ≫ e ≫ P.prodFst _ =
      lift (fst E.tot (G ⊗ G) ≫ e ≫ P.prodFst _) (snd E.tot (G ⊗ G) ≫ fst G G) ≫ P.act := by
    rw [← Category.assoc]
    refine (congrArg (· ≫ P.prodFst _) (T.act_pullbackFst y)).trans ?_
    rw [Category.assoc, act_prodFst, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
      Category.assoc]
  have ht : E.act ≫ t = lift (fst _ _ ≫ t) (snd E.tot (G ⊗ G) ≫ fst G G) ≫ Q.act := by
    refine m.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, ht₁, hae, Category.assoc, m.act_hom, comp_lift_assoc, lift_fst_assoc,
        lift_snd, Category.assoc, ht₁]
    · rw [Category.assoc, ht₂, E.act_proj, Category.assoc, Q.act_proj, lift_fst_assoc,
        Category.assoc, ht₂]
  have hh : E.act ≫ h = lift (fst _ _ ≫ h) (snd E.tot (G ⊗ G) ≫ fst G G) ≫ P₀.act := by
    have := E.flat
    have : Flat E.act.left := MorphismProperty.of_isPullback
      ((E.isPullback.map (Over.forget B))).flip E.flat
    have : Flat (E.act ≫ E.proj).left := by
      rw [Over.comp_left]
      infer_instance
    refine hd (E.act ≫ E.proj) ?_ fun {W} z x hzx => ?_
    · rw [Category.assoc, hh₀, Category.assoc, P₀.act_proj, lift_fst_assoc, Category.assoc, hh₀,
        reassoc_of% E.act_proj]
    · have hx : ((z ≫ fst _ _) ≫ e ≫ P.prodFst _) ≫ P.proj = x ≫ v := by
        rw [← hzx, Category.assoc, he, E.act_proj]
        simp only [Category.assoc]
      let x₁ := (P.isPullback_pullbackFst v).lift _ x hx
      have hx₁ : x₁ ≫ P.pullbackFst v = (z ≫ fst _ _) ≫ e ≫ P.prodFst _ :=
        IsPullback.lift_fst _ _ _ _
      have h₁ : (z ≫ fst _ _) ≫ h = x₁ ≫ θ.hom := hγ _ _ hx₁.symm
      have h₂ : (z ≫ E.act) ≫ h =
          (lift x₁ (z ≫ snd _ _ ≫ fst G G) ≫ (P.pullback v).act) ≫ θ.hom := hγ _ _ (by
        rw [Category.assoc, Category.assoc, P.act_pullbackFst, comp_lift_assoc, lift_fst_assoc,
          lift_snd, hx₁]
        refine (congrArg (z ≫ ·) hae).trans ?_
        rw [comp_lift_assoc, Category.assoc])
      rw [← Category.assoc, h₂, Category.assoc, θ.act_hom, comp_lift_assoc, comp_lift_assoc,
        lift_fst_assoc, lift_snd, ← h₁, Category.assoc]
  obtain ⟨θ', hθ', -⟩ := existsUnique_mapOver_of_equivariant ht₂ ht hh₀ hh
  refine ⟨θ', fun {W} z x hzx => ?_⟩
  -- a point of the torsor `P₀` over a cover
  let N := P₀.pullback ((z ≫ m.hom) ≫ P.proj ≫ w)
  refine N.cancel_proj ?_
  let b := (P₀.isPullback_pullbackFst w).lift (P₀.pullbackFst ((z ≫ m.hom) ≫ P.proj ≫ w))
    ((N.proj ≫ z ≫ m.hom) ≫ P.proj) (by simp only [Category.assoc, P₀.pullbackFst_proj, N])
  have hb : b ≫ (P₀.pullback w).proj = (N.proj ≫ z ≫ m.hom) ≫ P.proj := IsPullback.lift_snd _ _ _ _
  let a := (P.isPullback_prodFst (P₀.pullback w)).lift (N.proj ≫ z ≫ m.hom) b hb.symm
  have ha : a ≫ P.prodFst _ = N.proj ≫ z ≫ m.hom := IsPullback.lift_fst _ _ _ _
  have ha' : a ≫ T.proj = (N.proj ≫ z ≫ Q.proj) ≫ y := by
    rw [P.prod_proj, reassoc_of% ha]
    simp only [Category.assoc, m.isPullback.w]
  let ε := (T.isPullback_pullbackFst y).lift a (N.proj ≫ z ≫ Q.proj) ha'
  have hε : ε ≫ e = a := IsPullback.lift_fst _ _ _ _
  have hε' : ε ≫ E.proj = N.proj ≫ z ≫ Q.proj := IsPullback.lift_snd _ _ _ _
  have hεt : ε ≫ t = N.proj ≫ z := by
    refine m.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, ht₁, reassoc_of% hε, ha, Category.assoc]
    · rw [Category.assoc, ht₂, hε', Category.assoc]
  have hx : ε ≫ h = (N.proj ≫ x) ≫ θ.hom := hγ _ _ (by
    rw [Category.assoc, ← hzx, ← ha, ← hε, Category.assoc])
  rw [← Category.assoc, ← hεt, Category.assoc, hθ', hx, Category.assoc]

/-- **A map of torsors on a part of the base extends if and only if its translations do**, after any
change `y` of the base over which the part is dense. -/
theorem exists_extendedTranslation (θ : MapOver (v ≫ w) (P.pullback v) P₀) :
    ∃ γ : ((P.prod (P₀.pullback w)).pullback v).tot ⟶ G, ∀ {Y' : Over B} {y : Y' ⟶ Y}
      {Q : SchemeTorsor G Y'} (m : MapOver y Q P),
      (∀ {Z : Over B} (q : Z ⟶ Y') [Flat q.left] {a b : Z ⟶ P₀.tot},
        a ≫ P₀.proj = b ≫ P₀.proj → (∀ {W : Over B} (z : W ⟶ Z) (x : W ⟶ V),
          z ≫ q ≫ y = x ≫ v → z ≫ a = z ≫ b) → a = b) →
      ((∃ θ' : MapOver (y ≫ w) Q P₀, ∀ {W : Over B} (z : W ⟶ Q.tot) (x : W ⟶ (P.pullback v).tot),
        z ≫ m.hom = x ≫ P.pullbackFst v → z ≫ θ'.hom = x ≫ θ.hom) ↔
      ∃ γ' : ((P.prod (P₀.pullback w)).pullback y).tot ⟶ G, ∀ {W : Over B} (z : W ⟶ _) (x : W ⟶ _),
        z ≫ pullbackFst _ y = x ≫ pullbackFst _ v → z ≫ γ' = x ≫ γ) := by
  let T := P.prod (P₀.pullback w)
  have hT : T.proj ≫ w = (P.prodSnd (P₀.pullback w) ≫ P₀.pullbackFst w) ≫ P₀.proj := by
    rw [Category.assoc, P₀.pullbackFst_proj, P.prod_proj, Category.assoc,
      (P.isPullback_prodFst _).w_assoc]
  let x₁ : (T.pullback v).tot ⟶ (P.pullback v).tot := (P.isPullback_pullbackFst v).lift
    (T.pullbackFst v ≫ P.prodFst _) (T.pullback v).proj ((Category.assoc _ _ _).trans
      (T.pullbackFst_proj v))
  have hx₁ : x₁ ≫ P.pullbackFst v = T.pullbackFst v ≫ P.prodFst _ := IsPullback.lift_fst _ _ _ _
  have hx₁' : x₁ ≫ (P.pullback v).proj = (T.pullback v).proj := IsPullback.lift_snd _ _ _ _
  obtain ⟨γ, hγ, -⟩ := P₀.existsUnique_translation
    (T.pullbackFst v ≫ P.prodSnd _ ≫ P₀.pullbackFst w) (x₁ ≫ θ.hom) (by
      rw [Category.assoc, ← hT, Category.assoc, θ.isPullback.w, reassoc_of% hx₁',
        T.pullbackFst_proj_assoc])
  refine ⟨γ, fun {Y' y Q} m hd => ⟨fun ⟨θ', h⟩ => ?_, fun ⟨γ', h⟩ => ?_⟩⟩
  · have he : (T.pullbackFst y ≫ P.prodFst _) ≫ P.proj = (T.pullback y).proj ≫ y :=
      (Category.assoc _ _ _).trans (T.pullbackFst_proj y)
    let t : (T.pullback y).tot ⟶ Q.tot := m.isPullback.lift _ _ he
    have ht : t ≫ m.hom = T.pullbackFst y ≫ P.prodFst _ := m.isPullback.lift_fst _ _ he
    have ht' : t ≫ Q.proj = (T.pullback y).proj := m.isPullback.lift_snd _ _ he
    obtain ⟨γ', hγ', -⟩ := P₀.existsUnique_translation
      (T.pullbackFst y ≫ P.prodSnd _ ≫ P₀.pullbackFst w) (t ≫ θ'.hom) (by
        rw [Category.assoc, ← hT, Category.assoc, θ'.isPullback.w, reassoc_of% ht',
          T.pullbackFst_proj_assoc])
    refine ⟨γ', fun {W} z x hzx => ?_⟩
    have hx : z ≫ t ≫ θ'.hom = x ≫ x₁ ≫ θ.hom := by
      rw [← Category.assoc, ← Category.assoc x]
      refine h _ _ ?_
      rw [Category.assoc, ht, Category.assoc, hx₁, ← Category.assoc, hzx, Category.assoc]
    refine (P₀.existsUnique_translation (x ≫ T.pullbackFst v ≫ P.prodSnd _ ≫ P₀.pullbackFst w)
      (x ≫ x₁ ≫ θ.hom) ?_).unique ?_ ?_
    · rw [← hγ]
      simp only [Category.assoc, P₀.act_proj, lift_fst_assoc]
    · rw [← hx, ← hγ', comp_lift_assoc, reassoc_of% hzx]
    · rw [← hγ, comp_lift_assoc]
  · refine exists_mapOver_of_translation θ m hd γ' fun {W} z x hzx => ?_
    have hx : (z ≫ T.pullbackFst y) ≫ T.proj = (x ≫ (P.pullback v).proj) ≫ v := by
      rw [Category.assoc x, ← P.pullbackFst_proj, ← Category.assoc x, ← hzx, P.prod_proj]
      simp only [Category.assoc, T]
    let x₂ : W ⟶ (T.pullback v).tot := (T.isPullback_pullbackFst v).lift _ _ hx
    have hx₂ : x₂ ≫ T.pullbackFst v = z ≫ T.pullbackFst y := IsPullback.lift_fst _ _ _ _
    have hx₂' : x₂ ≫ (T.pullback v).proj = x ≫ (P.pullback v).proj := IsPullback.lift_snd _ _ _ _
    have e : x₂ ≫ x₁ = x := by
      refine (P.isPullback_pullbackFst v).hom_ext ?_ ?_
      · rw [Category.assoc, hx₁, reassoc_of% hx₂, ← hzx]
      · rw [Category.assoc, hx₁', hx₂']
    rw [comp_lift_assoc, h z x₂ hx₂.symm, ← e, Category.assoc, ← hγ, comp_lift_assoc,
      reassoc_of% hx₂]

end AlgebraicGeometry.SchemeTorsor

end
