/-
The associator of a slide below a prefix.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorNets
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SlideSegments
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeTurn

/-!
# A slide below a prefix

The two trees that differ by a slide are read from a corner in front of further branches `p` at
the root.  The evaluations then differ by the associator beside the colours of `p`.

## Main results

* `evalTree_associator_prefix`: the statement.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape

section Coherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The associator with the last factor split. -/
theorem associator_comp_split {A R K P Kf A₁ R₁ K₁ P₁ Kf₁ A₂ R₂ K₂ P₂ Kf₂ : Center C}
    (κ : Kf ≅ K ⊗ P) (κ₁ : Kf₁ ≅ K₁ ⊗ P₁) (κ₂ : Kf₂ ≅ K₂ ⊗ P₂)
    (a₁ : A₁ = A) (r₁ : R₁ = R) (k₁ : K₁ = K) (p₁ : P₁ = P) (q₁ : Kf₁ = Kf)
    (a₂ : A₂ = A) (r₂ : R₂ = R) (k₂ : K₂ = K) (p₂ : P₂ = P) (q₂ : Kf₂ = Kf)
    (hκ₁ : κ₁.hom ≫ eqToHom (congrArg₂ (· ⊗ ·) k₁ p₁) = eqToHom q₁ ≫ κ.hom)
    (hκ₂ : κ₂.hom ≫ eqToHom (congrArg₂ (· ⊗ ·) k₂ p₂) = eqToHom q₂ ≫ κ.hom)
    (e₁ : (A₁ ⊗ R₁) ⊗ Kf₁ = (A ⊗ R) ⊗ Kf) (e₂ : A ⊗ (R ⊗ Kf) = A₂ ⊗ (R₂ ⊗ Kf₂)) :
    (eqToHom e₁ ≫ (α_ A R Kf).hom ≫ eqToHom e₂) ≫
        A₂ ◁ (R₂ ◁ κ₂.hom ≫ (α_ R₂ K₂ P₂).inv) ≫ (α_ A₂ (R₂ ⊗ K₂) P₂).inv =
      ((A₁ ⊗ R₁) ◁ κ₁.hom ≫ (α_ (A₁ ⊗ R₁) K₁ P₁).inv) ≫
        ((eqToHom (congrArg₂ (· ⊗ ·) (congrArg₂ (· ⊗ ·) a₁ r₁) k₁) ≫ (α_ A R K).hom ≫
          eqToHom (congrArg₂ (· ⊗ ·) a₂.symm (congrArg₂ (· ⊗ ·) r₂.symm k₂.symm))) ⊗ₘ
            eqToHom (p₁.trans p₂.symm)) := by
  subst a₁ r₁ k₁ p₁ q₁ a₂ r₂ k₂ p₂ q₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hκ₁ hκ₂ ⊢
  rw [hκ₁, hκ₂]
  simp only [tensorHom_id]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← associator_naturality_right_assoc]
  simp

/-- Turning carries a morphism beside another one to the other side. -/
theorem turned_comp [RightRigidCategory C] [PivotalCategoryB C] {B₁ B₂ X₁ X₂ P₁ P₂ G₁ G₂ : C}
    (g : B₁ ⟶ B₂) (κ₁ : B₁ ⟶ X₁ ⊗ P₁) (κ₂ : B₂ ⟶ X₂ ⊗ P₂) (f : X₁ ⟶ X₂) (n : P₁ ⟶ P₂)
    (τ₁ : G₁ ⟶ P₁ ⊗ X₁) (τ₂ : G₂ ⟶ P₂ ⊗ X₂) (σ₂ : P₂ ⊗ X₂ ⟶ G₂) (v₁ : 𝟙_ C ⟶ B₁)
    (v₁' : 𝟙_ C ⟶ G₁) (v₂' : 𝟙_ C ⟶ G₂) (c₁ : P₁ ⊗ X₁ = P₁ ⊗ X₁) (d₁ : X₁ ⊗ P₁ = X₁ ⊗ P₁)
    (c₂ : P₂ ⊗ X₂ = P₂ ⊗ X₂) (d₂ : X₂ ⊗ P₂ = X₂ ⊗ P₂) (hg : g ≫ κ₂ = κ₁ ≫ (f ⊗ₘ n))
    (hτ : τ₂ ≫ σ₂ = 𝟙 G₂)
    (H₁ : v₁' ≫ τ₁ ≫ eqToHom c₁ = turnEquiv X₁ P₁ (v₁ ≫ κ₁ ≫ eqToHom d₁))
    (H₂ : v₂' ≫ τ₂ ≫ eqToHom c₂ = turnEquiv X₂ P₂ ((v₁ ≫ g) ≫ κ₂ ≫ eqToHom d₂)) :
    v₂' = v₁' ≫ τ₁ ≫ (n ⊗ₘ f) ≫ σ₂ := by
  simp only [eqToHom_refl, Category.comp_id, Category.assoc] at H₁ H₂
  have h := turnEquiv_comp_tensorHom (v₁ ≫ κ₁) f n
  simp only [Category.assoc] at h
  rw [hg, h, ← H₁] at H₂
  rw [← Category.comp_id v₂', ← hτ, ← Category.assoc, H₂]
  simp

end Coherence

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {o : Orientation M} {a r c p : TreeShape} {L P Q : D} {base : F → D}
  {Y : F → Option (Center C)}

/-- **The evaluations on two slid trees below a prefix differ by the associator beside it.** -/
theorem evalTree_associator_prefix {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
    {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {ι₁ : D₁ → D} {o₁ : Orientation M₁}
    {base₁ b₁ : F₁ → D₁} {Y₁ : F₁ → Option (Center C)} {f₁ : F₁}
    {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {ι₂ : D₂ → D} {o₂ : Orientation M₂} {baseB : F → D}
    {base₂ base₂' b₂ : F₂ → D₂} {Y₂ : F₂ → Option (Center C)} {f₂ : F₂}
    (hc₁ : EraseCompatible M M₁ ι₁ (M.flip L) o o₁ base base₁)
    (hn₁ : Y₁ (hc₁.1.faceMap (M.face (M.flip L))) = none)
    (hY₁ : ∀ f, Y₁ (hc₁.1.faceMap f) = Y f)
    (h₁ : IsTreeSphere M₁ base₁ Y₁ f₁ (spike (spike a r) (c.append p)))
    (hf₁ : hc₁.1.faceMap (M.face (M.flip L)) = f₁)
    (hc₂ : EraseCompatible M M₂ ι₂ Q o o₂ baseB base₂)
    (hn₂ : Y₂ (hc₂.1.faceMap (M.face Q)) = none) (hY₂ : ∀ f, Y₂ (hc₂.1.faceMap f) = Y f)
    (h₂ : IsTreeSphere M₂ base₂' Y₂ f₂ (spike a (spike r (c.append p))))
    (hf₂ : hc₂.1.faceMap (M.face Q) = f₂) (hL : ι₂ (base₂' f₂) = L)
    (hB : ∀ f, M.face (base f) = M.face (baseB f))
    (hBY : ∀ f, Y f ≠ none → base f = baseB f)
    (hoff : ∀ f, f ≠ M.face Q → f ≠ M.face (M.flip Q) → base f = baseB f)
    (hb' : ∀ f, M₂.face (base₂ f) = M₂.face (base₂' f))
    (hbY' : ∀ f, Y₂ f ≠ none → base₂ f = base₂' f)
    (hΔ : walk M (M.flip L) = [M.flip L, P, Q])
    (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) L =
      a.len (r.len ((c.append p).len 0 + 1) + 1) + 1)
    (hQ : a.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) = M.flip Q)
    (hP : r.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip Q)) = M.flip P)
    (hp : p.len 0 ≠ 0)
    (g₁ : IsTreeSphere M₁ b₁ Y₁ f₁ (p.append (spike (spike a r) c)))
    (hb₁ : ∀ f, M₁.face (base₁ f) = M₁.face (b₁ f)) (hbY₁ : ∀ f, Y₁ f ≠ none → base₁ f = b₁ f)
    (hj₁ : b₁ f₁ = (spike (spike a r) c).last (⇑(M₁.rot⁻¹ * M₁.flip)) (base₁ f₁))
    (g₂ : IsTreeSphere M₂ b₂ Y₂ f₂ (p.append (spike a (spike r c))))
    (hb₂ : ∀ f, M₂.face (base₂' f) = M₂.face (b₂ f))
    (hbY₂ : ∀ f, Y₂ f ≠ none → base₂' f = b₂ f)
    (hj₂ : b₂ f₂ = (spike a (spike r c)).last (⇑(M₂.rot⁻¹ * M₂.flip)) (base₂' f₂)) :
    let s := ⇑(M.rot⁻¹ * M.flip)
    let z := fun i => treeColour (Y (M.face (M.flip i)))
    let s₁ := ⇑(M₁.rot⁻¹ * M₁.flip)
    let z₁ := fun i => treeColour (Y₁ (M₁.face (M₁.flip i)))
    let s₂ := ⇑(M₂.rot⁻¹ * M₂.flip)
    let z₂ := fun i => treeColour (Y₂ (M₂.face (M₂.flip i)))
    ∃ (e₁ : p.block s₁ z₁ (b₁ f₁) ⊗ (spike (spike a r) c).block s₁ z₁ (p.last s₁ (b₁ f₁)) =
        p.block s z (c.last s (s (M.flip P))) ⊗ ((a.block s z (s L) ⊗
          r.block s z (s (M.flip Q))) ⊗ c.block s z (s (M.flip P))))
      (e₂ : p.block s z (c.last s (s (M.flip P))) ⊗ (a.block s z (s L) ⊗
          (r.block s z (s (M.flip Q)) ⊗ c.block s z (s (M.flip P)))) =
        p.block s₂ z₂ (b₂ f₂) ⊗ (spike a (spike r c)).block s₂ z₂ (p.last s₂ (b₂ f₂))),
      ∀ x : extendedSpace k C M o base Y,
        evalTree k o₂ g₂ (extendedRebase k o₂ hb₂ hbY₂ (extendedRebase k o₂ hb' hbY'
          (extendedEraseEdgeNet k hc₂ hn₂ (extendedPrecomp
            (fun f => eqToHom (congrArg discSource (hY₂ f))) (extendedRebase k o hB hBY x))))) =
          evalTree k o₁ g₁ (extendedRebase k o₁ hb₁ hbY₁ (extendedEraseEdgeNet k hc₁ hn₁
              (extendedPrecomp (fun f => eqToHom (congrArg discSource (hY₁ f))) x))) ≫
            ((appendIso s₁ z₁ p (spike (spike a r) c) (b₁ f₁)).hom ≫ eqToHom e₁ ≫
              p.block s z (c.last s (s (M.flip P))) ◁ (α_ _ _ _).hom ≫ eqToHom e₂ ≫
                (appendIso s₂ z₂ p (spike a (spike r c)) (b₂ f₂)).inv).f := by
  intro s z s₁ z₁ s₂ z₂
  -- the segments of the branches
  obtain ⟨sa₁, sr₁, sc₁⟩ := EraseCompatible.nested_segments hc₁ hf₁ hΔ hn hQ hP
  obtain ⟨sa₂, sr₂, sc₂⟩ := EraseCompatible.beside_segments hc₂ hf₂ hL hΔ hn hQ hP
  set i₁ := base₁ f₁
  set i₂ := base₂' f₂
  set cs₁ := s₁ (r.last s₁ (s₁ (a.last s₁ (s₁ (s₁ i₁)))))
  set cs₂ := s₂ (r.last s₂ (s₂ (s₂ (a.last s₂ (s₂ i₂)))))
  have hlen := len_append c p 0
  have hcp := c.len_eq_add (p.len 0)
  have cut : ∀ {D' : Type t} {s' : D' → D'} {ι : D' → D} {x : D'}
      (_ : ∀ m < (c.append p).len 0, ι (s'^[m] x) = s^[m] (s (M.flip P))),
      (∀ m < c.len (p.len 0), ι (s'^[m] x) = s^[m] (s (M.flip P))) ∧
        ∀ m < p.len 0, ι (s'^[m] (c.last s' x)) = s^[m] (c.last s (s (M.flip P))) := by
    intro D' s' ι x h
    refine ⟨fun m hm => h m (by omega), fun m hm => ?_⟩
    have := h (c.len m) (by rw [c.len_eq_add m]; omega)
    rwa [c.iterate_len s', c.iterate_len s] at this
  obtain ⟨hcs₁, hps₁⟩ := cut sc₁
  obtain ⟨hcs₂, hps₂⟩ := cut sc₂
  have hz₁ : z₁ = z ∘ ι₁ := funext fun i => congrArg treeColour <| by
    rw [← hc₁.1.faceMap_face, hY₁, hc₁.1.flip_apply]
  have hz₂ : z₂ = z ∘ ι₂ := funext fun i => congrArg treeColour <| by
    rw [← hc₂.1.faceMap_face, hY₂, hc₂.1.flip_apply]
  have bmap₁ := fun (T : TreeShape) (n : ℕ) {i : D₁} {i' : D}
    (h : ∀ m < T.len n, ι₁ (s₁^[m] i) = s^[m] i') =>
      (congrArg (fun w => T.block s₁ w i) hz₁).trans (block_map s₁ s ι₁ z T n h)
  have bmap₂ := fun (T : TreeShape) (n : ℕ) {i : D₂} {i' : D}
    (h : ∀ m < T.len n, ι₂ (s₂^[m] i) = s^[m] i') =>
      (congrArg (fun w => T.block s₂ w i) hz₂).trans (block_map s₂ s ι₂ z T n h)
  have ea₁ := bmap₁ a 0 sa₁
  have er₁ := bmap₁ r 0 sr₁
  have ec₁ := bmap₁ c (p.len 0) hcs₁
  have ep₁ := bmap₁ p 0 hps₁
  have ef₁ := bmap₁ (c.append p) 0 sc₁
  have ea₂ := bmap₂ a 0 sa₂
  have er₂ := bmap₂ r 0 sr₂
  have ec₂ := bmap₂ c (p.len 0) hcs₂
  have ep₂ := bmap₂ p 0 hps₂
  have ef₂ := bmap₂ (c.append p) 0 sc₂
  have natural : ∀ {D' : Type t} {s' : D' → D'} {ι : D' → D} {z' : D' → Center C} (_ : z' = z ∘ ι)
      {x : D'} (_ : ∀ m < (c.append p).len 0, ι (s'^[m] x) = s^[m] (s (M.flip P)))
      (q : (c.append p).block s' z' x = (c.append p).block s z (s (M.flip P)))
      (q' : c.block s' z' x ⊗ p.block s' z' (c.last s' x) =
        c.block s z (s (M.flip P)) ⊗ p.block s z (c.last s (s (M.flip P)))),
      (appendIso s' z' c p x).hom ≫ eqToHom q' =
        eqToHom q ≫ (appendIso s z c p (s (M.flip P))).hom := by
    rintro D' s' ι _ rfl x hx q q'
    exact appendIso_map s' s ι z c p 0 hx q q'
  have nat₁ := natural hz₁ sc₁ ef₁ (congrArg₂ (· ⊗ ·) ec₁ ep₁)
  have nat₂ := natural hz₂ sc₂ ef₂ (congrArg₂ (· ⊗ ·) ec₂ ep₂)
  -- the slide at the root
  obtain ⟨E₁, E₂, hassoc⟩ := evalTree_associator k (o := o) hc₁ hn₁ hY₁ h₁ hf₁ hc₂ hn₂ hY₂ h₂ hf₂
    hL hB hBY hoff hb' hbY' hΔ hn hQ hP
  -- the two roots
  have h₁' : IsTreeSphere M₁ base₁ Y₁ f₁ ((spike (spike a r) c).append p) := h₁
  have h₂' : IsTreeSphere M₂ base₂' Y₂ f₂ ((spike a (spike r c)).append p) := h₂
  have hi₁ : p.last s₁ (b₁ f₁) = i₁ := hj₁ ▸ h₁'.last_last
  have hi₂ : p.last s₂ (b₂ f₂) = i₂ := hj₂ ▸ h₂'.last_last
  have hb₁' : b₁ f₁ = c.last s₁ cs₁ := hj₁
  have hb₂' : b₂ f₂ = c.last s₂ cs₂ := hj₂
  have hA₁ : (spike (spike a r) c).block s₁ z₁ i₁ = (a.block s z (s L) ⊗
      r.block s z (s (M.flip Q))) ⊗ c.block s z (s (M.flip P)) :=
    congrArg₂ (· ⊗ ·) (congrArg₂ (· ⊗ ·) ea₁ er₁) ec₁
  have hA₂ : (spike a (spike r c)).block s₂ z₂ i₂ = a.block s z (s L) ⊗
      (r.block s z (s (M.flip Q)) ⊗ c.block s z (s (M.flip P))) :=
    congrArg₂ (· ⊗ ·) ea₂ (congrArg₂ (· ⊗ ·) er₂ ec₂)
  refine ⟨by rw [hi₁, hb₁', ep₁, hA₁], by rw [hi₂, hb₂', ep₂, hA₂], fun x => ?_⟩
  set u₁ := extendedEraseEdgeNet k hc₁ hn₁
    (extendedPrecomp (fun f => eqToHom (congrArg discSource (hY₁ f))) x)
  set u₂ := extendedRebase k o₂ hb' hbY' (extendedEraseEdgeNet k hc₂ hn₂ (extendedPrecomp
    (fun f => eqToHom (congrArg discSource (hY₂ f))) (extendedRebase k o hB hBY x)))
  have T₁ := evalTree_turn k h₁' g₁ hb₁ hbY₁ hj₁ hp hi₁ u₁
  have T₂ := evalTree_turn k h₂' g₂ hb₂ hbY₂ hj₂ hp hi₂ u₂
  have coh := associator_comp_split (appendIso s z c p (s (M.flip P)))
    (appendIso s₁ z₁ c p cs₁) (appendIso s₂ z₂ c p cs₂) ea₁ er₁ ec₁ ep₁ ef₁ ea₂ er₂ ec₂ ep₂ ef₂
    nat₁ nat₂ E₁ E₂
  -- the composite on the split evaluations
  have key : ∀ {B₁ B₂ X₁ X₂ P₁ P₁' P₂ P₂' G₁ G₂ : Center C} {Y₁' Y₂' : Center C}
      (κ₁ : B₁ ⟶ X₁ ⊗ P₁) (κ₂ : B₂ ⟶ X₂ ⊗ P₂) (g : B₁ ⟶ B₂) (f : X₁ ⟶ X₂) (n : P₁ ⟶ P₂)
      (qP₁ : P₁ = P₁') (qP₂ : P₂ = P₂') (qY₁ : Y₁' = X₁) (qY₂ : Y₂' = X₂)
      (τ₁ : G₁ ⟶ P₁' ⊗ Y₁') (τ₂ : G₂ ≅ P₂' ⊗ Y₂') (v₁ : 𝟙_ C ⟶ B₁.1) (v₁' : 𝟙_ C ⟶ G₁.1)
      (v₂' : 𝟙_ C ⟶ G₂.1) (v₂ : 𝟙_ C ⟶ B₂.1) (hv : v₂ = v₁ ≫ g.f)
      (c₁ : P₁'.1 ⊗ Y₁'.1 = P₁'.1 ⊗ X₁.1) (d₁ : X₁.1 ⊗ P₁.1 = X₁.1 ⊗ P₁'.1)
      (c₂ : P₂'.1 ⊗ Y₂'.1 = P₂'.1 ⊗ X₂.1) (d₂ : X₂.1 ⊗ P₂.1 = X₂.1 ⊗ P₂'.1)
      (hg : g ≫ κ₂ = κ₁ ≫ (f ⊗ₘ n))
      (H₁ : v₁' ≫ τ₁.f ≫ eqToHom c₁ = turnEquiv X₁.1 P₁'.1 (v₁ ≫ κ₁.f ≫ eqToHom d₁))
      (H₂ : v₂' ≫ τ₂.hom.f ≫ eqToHom c₂ =
        turnEquiv X₂.1 P₂'.1 (v₂ ≫ κ₂.f ≫ eqToHom d₂)),
      v₂' = v₁' ≫ (τ₁ ≫ ((eqToHom qP₁.symm ≫ n ≫ eqToHom qP₂) ⊗ₘ
        (eqToHom qY₁ ≫ f ≫ eqToHom qY₂.symm)) ≫ τ₂.inv).f := by
    intro B₁ B₂ X₁ X₂ P₁ P₁' P₂ P₂' G₁ G₂ Y₁' Y₂' κ₁ κ₂ g f n qP₁ qP₂ qY₁ qY₂ τ₁ τ₂ v₁ v₁'
      v₂' v₂ hv c₁ d₁ c₂ d₂ hg H₁ H₂
    subst qP₁ qP₂ qY₁ qY₂ hv
    exact (turned_comp g.f κ₁.f κ₂.f f.f n.f τ₁.f τ₂.hom.f τ₂.inv.f v₁ v₁' v₂' c₁ d₁ c₂ d₂
      (congrArg (fun m => m.f) hg) (congrArg (fun m => m.f) τ₂.hom_inv_id) H₁ H₂).trans (by simp)
  refine (key (qP₁ := congrArg (fun i => p.block s₁ z₁ i) hj₁.symm)
    (qP₂ := congrArg (fun i => p.block s₂ z₂ i) hj₂.symm)
    (qY₁ := congrArg (fun i => (spike (spike a r) c).block s₁ z₁ i) hi₁)
    (qY₂ := congrArg (fun i => (spike a (spike r c)).block s₂ z₂ i) hi₂)
    (τ₂ := appendIso s₂ z₂ p (spike a (spike r c)) (b₂ f₂)) (hg := coh) (H₁ := T₁)
    (H₂ := T₂) (hv := hassoc x)).trans ?_
  · refine congrArg (_ ≫ ·) (congrArg Center.Hom.f (congrArg (_ ≫ ·) ?_))
    have fin : ∀ {P P₁ P₂ A R K A₁ R₁ K₁ A₂ R₂ K₂ X₁ Y₁ Q₁ Q₂ Z : Center C} (τ₂ : Q₂ ⊗ Y₁ ⟶ Z)
        (a₁ : A₁ = A) (r₁ : R₁ = R) (k₁ : K₁ = K) (a₂ : A₂ = A) (r₂ : R₂ = R) (k₂ : K₂ = K)
        (p₁ : P₁ = P) (p₂ : P₂ = P) (q₁ : P₁ = Q₁) (q₂ : P₂ = Q₂) (y₁ : X₁ = (A₁ ⊗ R₁) ⊗ K₁)
        (y₂ : A₂ ⊗ (R₂ ⊗ K₂) = Y₁)
        (h₁ : Q₁ ⊗ X₁ = P ⊗ ((A ⊗ R) ⊗ K)) (h₂ : P ⊗ (A ⊗ (R ⊗ K)) = Q₂ ⊗ Y₁),
        ((eqToHom q₁.symm ≫ eqToHom (p₁.trans p₂.symm) ≫ eqToHom q₂) ⊗ₘ
          (eqToHom y₁ ≫ (eqToHom (congrArg₂ (· ⊗ ·) (congrArg₂ (· ⊗ ·) a₁ r₁) k₁) ≫
            (α_ A R K).hom ≫
            eqToHom (congrArg₂ (· ⊗ ·) a₂.symm (congrArg₂ (· ⊗ ·) r₂.symm k₂.symm))) ≫
              eqToHom y₂)) ≫ τ₂ =
          eqToHom h₁ ≫ P ◁ (α_ A R K).hom ≫ eqToHom h₂ ≫ τ₂ := by
      intro P P₁ P₂ A R K A₁ R₁ K₁ A₂ R₂ K₂ X₁ Y₁ Q₁ Q₂ Z τ₂ a₁ r₁ k₁ a₂ r₂ k₂ p₁ p₂ q₁ q₂
        y₁ y₂ h₁ h₂
      subst a₁ r₁ k₁ a₂ r₂ k₂ p₂ q₁ q₂ y₁ y₂
      subst p₁
      simp
    exact fin _ ea₁ er₁ ec₁ ea₂ er₂ ec₂ ep₁ ep₂ (congrArg (fun i => p.block s₁ z₁ i) hb₁'.symm)
      (congrArg (fun i => p.block s₂ z₂ i) hb₂'.symm)
      (congrArg (fun i => (spike (spike a r) c).block s₁ z₁ i) hi₁)
      (congrArg (fun i => (spike a (spike r c)).block s₂ z₂ i) hi₂.symm) _ _

end ShortProofs.TuraevViroExtended
