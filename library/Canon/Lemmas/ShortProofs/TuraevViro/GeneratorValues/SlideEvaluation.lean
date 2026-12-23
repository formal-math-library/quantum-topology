/-
The evaluations on the two trees of a slide, read through the sides of bands.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SlidePrefix
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SlideTree
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainRebase

/-!
# The associator of a slide through maps of the words

The darts of the two tree spheres of a slide are read in two sets of sides, the colours at the
leaves with them.  The evaluations then differ by the associator of the blocks on these sides.

## Main results

* `exists_evalTree_slide`: the statement.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape

/-- The associator between two ways of splitting equal blocks. -/
theorem whiskerLeft_associator_congr {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {B₁ B₁' B₂ B₂' P₁ Y₁ P₀ A₀ R₀ K₀ P A R K P₂ Y₂ P₂' Y₂' : C} (τ₁ : B₁ ≅ P₁ ⊗ Y₁)
    (τ₁' : B₁' ≅ P ⊗ ((A ⊗ R) ⊗ K)) (τ₂ : B₂ ≅ P₂ ⊗ Y₂) (τ₂' : B₂' ≅ P₂' ⊗ Y₂')
    (hP : P₀ = P) (hA : A₀ = A) (hR : R₀ = R) (hK : K₀ = K) (b₁ : B₁ = B₁') (b₂ : B₂ = B₂')
    (u₁ : P₁ = P) (u₁' : Y₁ = (A ⊗ R) ⊗ K) (u₂ : P₂ = P₂') (u₂' : Y₂ = Y₂')
    (n₁ : τ₁.hom ≫ eqToHom (congrArg₂ (· ⊗ ·) u₁ u₁') = eqToHom b₁ ≫ τ₁'.hom)
    (n₂ : τ₂.hom ≫ eqToHom (congrArg₂ (· ⊗ ·) u₂ u₂') = eqToHom b₂ ≫ τ₂'.hom)
    (e₁ : P₁ ⊗ Y₁ = P₀ ⊗ ((A₀ ⊗ R₀) ⊗ K₀)) (e₂ : P₀ ⊗ (A₀ ⊗ (R₀ ⊗ K₀)) = P₂ ⊗ Y₂)
    (e : P ⊗ (A ⊗ (R ⊗ K)) = P₂' ⊗ Y₂') :
    (τ₁.hom ≫ eqToHom e₁ ≫ P₀ ◁ (α_ A₀ R₀ K₀).hom ≫ eqToHom e₂ ≫ τ₂.inv) ≫ eqToHom b₂ =
      eqToHom b₁ ≫ τ₁'.hom ≫ P ◁ (α_ A R K).hom ≫ eqToHom e ≫ τ₂'.inv := by
  subst hP hA hR hK b₁ b₂ u₁ u₁' u₂ u₂'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at n₁ n₂ ⊢
  rw [n₁, Iso.ext n₂]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {Dk Vk Ek Fk R₀ X₀ Y₀ J₀ R₂ X₂ Y₂ J₂ Rm₁ Rm₂ : Type t} [Finite Dk] [Finite R₀] [Finite R₂]
  {K : CombinatorialMapB Dk Vk Ek Fk} {K₀ : CombinatorialMapB R₀ X₀ Y₀ J₀}
  {K₂ : CombinatorialMapB R₂ X₂ Y₂ J₂} {sK : Orientation K} {oK₀ : Orientation K₀}
  {oK₂ : Orientation K₂} {g gB : Fk → Dk} {g₀ c₁ : J₀ → R₀} {g₂ c₂ : J₂ → R₂}
  {U : Fk → Option (Center C)} {U₀ : J₀ → Option (Center C)} {U₂ : J₂ → Option (Center C)}
  {i₀ : R₀ → Dk} {i₂ : R₂ → Dk} {f₀ : J₀} {f₂ : J₂} {LK PK QK : Dk} {a r₀ c q : TreeShape}
  {σ₁ : Rm₁ → Rm₁} {σ₂ : Rm₂ → Rm₂} {b₁ : Rm₁} {b₂ : Rm₂}
  {z₁ : Rm₁ → Center C} {z₂ : Rm₂ → Center C} (φ₁ : R₀ → Rm₁) (φ₂ : R₂ → Rm₂)

/-- **The evaluations differ by the associator of the blocks on the sides.** -/
theorem exists_evalTree_slide
    (hc₀ : EraseCompatible K K₀ i₀ (K.flip LK) sK oK₀ g g₀)
    (hn₀ : U₀ (hc₀.1.faceMap (K.face (K.flip LK))) = none)
    (hU₀ : ∀ f, U₀ (hc₀.1.faceMap f) = U f)
    (hf₁ : hc₀.1.faceMap (K.face (K.flip LK)) = f₀)
    (hc₂ : EraseCompatible K K₂ i₂ QK sK oK₂ gB g₂)
    (hn₂ : U₂ (hc₂.1.faceMap (K.face QK)) = none) (hU₂ : ∀ f, U₂ (hc₂.1.faceMap f) = U f)
    (hf₂ : hc₂.1.faceMap (K.face QK) = f₂)
    (hgB : ∀ f, K.face (g f) = K.face (gB f)) (hgY : ∀ f, U f ≠ none → g f = gB f)
    (hoff : ∀ f, f ≠ K.face QK → f ≠ K.face (K.flip QK) → g f = gB f)
    (hΔ : walk K (K.flip LK) = [K.flip LK, PK, QK]) (hq : q.len 0 ≠ 0)
    (g₁T : IsTreeSphere K₀ c₁ U₀ f₀ (q.append (spike (spike a r₀) c)))
    (hc₁ : ∀ f, K₀.face (g₀ f) = K₀.face (c₁ f)) (hcY₁ : ∀ f, U₀ f ≠ none → g₀ f = c₁ f)
    (hj₀ : g₀ f₀ = q.last (⇑(K₀.rot⁻¹ * K₀.flip)) (c₁ f₀))
    (g₂T : IsTreeSphere K₂ c₂ U₂ f₂ (q.append (spike a (spike r₀ c))))
    (hc₂' : ∀ f, K₂.face (g₂ f) = K₂.face (c₂ f)) (hcY₂ : ∀ f, U₂ f ≠ none → g₂ f = c₂ f)
    (hjL : i₂ (q.last (⇑(K₂.rot⁻¹ * K₂.flip)) (c₂ f₂)) = LK)
    (hw₁ : ∀ m < (q.append (spike (spike a r₀) c)).len 0,
      φ₁ ((⇑(K₀.rot⁻¹ * K₀.flip))^[m] (c₁ f₀)) = σ₁^[m] b₁)
    (hcol₁ : ∀ i ∈ (q.append (spike (spike a r₀) c)).leaves (⇑(K₀.rot⁻¹ * K₀.flip)) (c₁ f₀),
      treeColour (U₀ (K₀.face (K₀.flip i))) = z₁ (φ₁ i))
    (hw₂ : ∀ m < (q.append (spike a (spike r₀ c))).len 0,
      φ₂ ((⇑(K₂.rot⁻¹ * K₂.flip))^[m] (c₂ f₂)) = σ₂^[m] b₂)
    (hcol₂ : ∀ i ∈ (q.append (spike a (spike r₀ c))).leaves (⇑(K₂.rot⁻¹ * K₂.flip)) (c₂ f₂),
      treeColour (U₂ (K₂.face (K₂.flip i))) = z₂ (φ₂ i)) :
    let ρ := q.last σ₁ b₁
    let posR := σ₁ (a.last σ₁ (σ₁ (σ₁ ρ)))
    ∃ (e : q.block σ₁ z₁ b₁ ⊗ (a.block σ₁ z₁ (σ₁ (σ₁ ρ)) ⊗ (r₀.block σ₁ z₁ posR ⊗
          c.block σ₁ z₁ (σ₁ (r₀.last σ₁ posR)))) =
        q.block σ₂ z₂ b₂ ⊗ (spike a (spike r₀ c)).block σ₂ z₂ (q.last σ₂ b₂))
      (eB₁ : treeBlock K₀ c₁ U₀ f₀ (q.append (spike (spike a r₀) c)) =
        (q.append (spike (spike a r₀) c)).block σ₁ z₁ b₁)
      (eB₂ : treeBlock K₂ c₂ U₂ f₂ (q.append (spike a (spike r₀ c))) =
        (q.append (spike a (spike r₀ c))).block σ₂ z₂ b₂),
      ∀ x : extendedSpace k C K sK g U,
        evalTree k oK₂ g₂T (extendedRebase k oK₂ hc₂' hcY₂ (extendedEraseEdgeNet k hc₂ hn₂
            (extendedPrecomp (fun f => eqToHom (congrArg discSource (hU₂ f)))
              (extendedRebase k sK hgB hgY x)))) ≫ eqToHom (congrArg (·.1) eB₂) =
          (evalTree k oK₀ g₁T (extendedRebase k oK₀ hc₁ hcY₁ (extendedEraseEdgeNet k hc₀ hn₀
            (extendedPrecomp (fun f => eqToHom (congrArg discSource (hU₀ f))) x))) ≫
              eqToHom (congrArg (·.1) eB₁)) ≫
            ((appendIso σ₁ z₁ q (spike (spike a r₀) c) b₁).hom ≫
              q.block σ₁ z₁ b₁ ◁ (α_ _ _ _).hom ≫ eqToHom e ≫
                (appendIso σ₂ z₂ q (spike a (spike r₀ c)) b₂).inv).f := by
  classical
  intro ρ posR
  set sk := ⇑(K.rot⁻¹ * K.flip)
  set s₁ := ⇑(K₀.rot⁻¹ * K₀.flip)
  set s₂ := ⇑(K₂.rot⁻¹ * K₂.flip)
  let g₃ : J₂ → R₂ := Function.update g₂ f₂ (q.last s₂ (c₂ f₂))
  have hg₃ : ∀ f, K₂.face (g₃ f) = f := fun f => by
    by_cases e : f = f₂
    · rw [e, show g₃ f₂ = q.last s₂ (c₂ f₂) from Function.update_self ..]
      refine Eq.trans ((congrArg K₂.face (q.iterate_len s₂ 0 _)).symm.trans ?_) (g₂T.face_base f₂)
      exact (((K₂.face_eq_iff _ _).2 ⟨(q.len 0 : ℤ), by
        rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]⟩)).symm
    · rw [show g₃ f = g₂ f from Function.update_of_ne e _ _]
      exact hc₂.2.2.2.2.1 f
  have hbY₂ : ∀ f, U₂ f ≠ none → g₂ f = g₃ f := fun f hf =>
    (Function.update_of_ne (show f ≠ f₂ from fun e => hf (e ▸ g₂T.ordinary)) _ _).symm
  have hj₂ : g₃ f₂ = q.last s₂ (c₂ f₂) := Function.update_self ..
  have t₁ := g₁T.turn hc₀.2.2.2.2.1 hj₀
  have t₂ := g₂T.turn hg₃ hj₂
  obtain ⟨hn, hQ, hPr⟩ := EraseCompatible.triangle_branches (a := a) (r := r₀) (c := c.append q)
    hc₀ hf₁ hΔ t₁
  have hlast₁ : c₁ f₀ = (spike (spike a r₀) c).last s₁ (g₀ f₀) := by
    rw [hj₀]
    exact g₁T.last_last.symm
  have hlast₂ : c₂ f₂ = (spike a (spike r₀ c)).last s₂ (g₃ f₂) := by
    rw [hj₂]
    exact g₂T.last_last.symm
  obtain ⟨e₁, e₂, hev⟩ := evalTree_associator_prefix (a := a) (r := r₀) (c := c) (p := q)
    (base := g) (b₁ := c₁) (b₂ := c₂) k hc₀ hn₀ hU₀ t₁ hf₁ hc₂ hn₂ hU₂ t₂ hf₂ (hj₂ ▸ hjL) hgB
    hgY hoff (fun f => (hc₂.2.2.2.2.1 f).trans (hg₃ f).symm) hbY₂ hΔ hn hQ hPr hq g₁T hc₁ hcY₁
    hlast₁ g₂T (fun f => (hg₃ f).trans (g₂T.face_base f).symm)
    (fun f hf => (hbY₂ f hf).symm.trans (hcY₂ f hf)) hlast₂
  -- the blocks
  set zK := fun i => treeColour (U (K.face (K.flip i)))
  set zA := fun i => treeColour (U₀ (K₀.face (K₀.flip i))) with hzA
  have hzK : zA = zK ∘ i₀ := funext fun i => congrArg treeColour <| by
    rw [← hc₀.1.faceMap_face, hU₀, hc₀.1.flip_apply]
  obtain ⟨eb₁, ep₁, ey₁, nat₁⟩ := appendIso_transfer φ₁ q (spike (spike a r₀) c)
    (fun m hm => hw₁ m hm) (z := zA) (z' := z₁) hcol₁
  obtain ⟨eb₂, ep₂, ey₂, nat₂⟩ := appendIso_transfer φ₂ q (spike a (spike r₀ c))
    (fun m hm => hw₂ m hm) (z := fun i => treeColour (U₂ (K₂.face (K₂.flip i)))) (z' := z₂)
    hcol₂
  have hlenX : (spike (spike a r₀) c).len 0 = a.len (r₀.len (c.len 0 + 1) + 1) + 2 := by
    simp only [len]
  have hρ : ∀ m < a.len (r₀.len (c.len 0 + 1) + 1),
      φ₁ (s₁^[m] (s₁ (s₁ (g₀ f₀)))) = σ₁^[m] (σ₁ (σ₁ ρ)) := fun m hm => by
    have := hw₁ (q.len (m + 2)) (by
      rw [len_append, q.len_eq_add (m + 2), q.len_eq_add ((spike (spike a r₀) c).len 0), hlenX]
      omega)
    rwa [q.iterate_len s₁, q.iterate_len σ₁, ← hj₀, Function.iterate_add_apply,
      Function.iterate_add_apply] at this
  obtain ⟨φa, hrest⟩ := a.branch_segments φ₁ hρ
  obtain ⟨φr, φc⟩ := r₀.branch_segments φ₁ hrest
  obtain ⟨sa, sr, sc⟩ := EraseCompatible.nested_segments hc₀ hf₁ hΔ hn hQ hPr
  have hcq := len_append c q 0
  have hclen := c.len_eq_add (q.len 0)
  have sc' : ∀ m < c.len 0, _ := fun m hm => sc m (by omega)
  have sq : ∀ m < q.len 0, i₀ (s₁^[m] (c.last s₁ (s₁ (r₀.last s₁ (s₁ (a.last s₁
      (s₁ (s₁ (g₀ f₀))))))))) = sk^[m] (c.last sk (sk (K.flip PK))) := fun m hm => by
    have := sc (c.len m) (by rw [c.len_eq_add m]; omega)
    rwa [c.iterate_len s₁, c.iterate_len sk] at this
  have hcolX : ∀ i ∈ (spike (spike a r₀) c).leaves s₁ (g₀ f₀), zA i = z₁ (φ₁ i) := fun i hi =>
    hcol₁ i (by rw [leaves_append, ← hj₀]; exact List.mem_append_right _ hi)
  have comp : ∀ (T : TreeShape) (i : R₀) (y : Dk) (b : Rm₁),
      (∀ m < T.len 0, i₀ (s₁^[m] i) = sk^[m] y) → (∀ m < T.len 0, φ₁ (s₁^[m] i) = σ₁^[m] b) →
      (∀ x ∈ T.leaves s₁ i, zA x = z₁ (φ₁ x)) → T.block sk zK y = T.block σ₁ z₁ b :=
    fun T i y b hy hb hz => ((congrArg (fun z => T.block s₁ z i) hzK).trans
      (block_map s₁ sk i₀ zK T 0 hy)).symm.trans
        ((block_congr s₁ T i (z' := z₁ ∘ φ₁) hz).trans (block_map s₁ σ₁ φ₁ z₁ T 0 hb))
  have hA := comp a _ _ _ sa φa fun i hi => hcolX i
    (List.mem_append_left _ (List.mem_append_left _ hi))
  have hR := comp r₀ _ _ posR sr φr fun i hi => hcolX i 
    (List.mem_append_left _ (List.mem_append_right _ hi))
  have hK := comp c _ _ (σ₁ (r₀.last σ₁ posR)) sc' φc fun i hi =>
    hcolX i (List.mem_append_right _ hi)
  have hPb : q.block sk zK (c.last sk (sk (K.flip PK))) = q.block σ₁ z₁ b₁ :=
    comp q (c₁ f₀) _ _ (by rw [hlast₁]; exact sq) (fun m hm => hw₁ m (by
      rw [len_append, q.len_eq_add ((spike (spike a r₀) c).len 0)]
      omega)) fun i hi => hcol₁ i (by rw [leaves_append]; exact List.mem_append_left _ hi)
  have e : q.block σ₁ z₁ b₁ ⊗ (a.block σ₁ z₁ (σ₁ (σ₁ ρ)) ⊗ (r₀.block σ₁ z₁ posR ⊗
      c.block σ₁ z₁ (σ₁ (r₀.last σ₁ posR)))) =
      q.block σ₂ z₂ b₂ ⊗ (spike a (spike r₀ c)).block σ₂ z₂ (q.last σ₂ b₂) :=
    ((congrArg₂ (· ⊗ ·) hPb (congrArg₂ (· ⊗ ·) hA (congrArg₂ (· ⊗ ·) hR hK))).symm.trans e₂).trans
      (congrArg₂ (· ⊗ ·) ep₂ ey₂)
  refine ⟨e, eb₁, eb₂, fun x => ?_⟩
  refine (congrArg (· ≫ _) ((congrArg (evalTree k oK₂ g₂T)
    (extendedRebase_trans _ _ _ _ _).symm).trans (hev x))).trans ?_
  have key : ∀ {B₁ B₁' B₂ B₂' : Center C} (X : B₁ ⟶ B₂) (X' : B₁' ⟶ B₂') (q₁ : B₁ = B₁')
      (q₂ : B₂ = B₂') (_ : X ≫ eqToHom q₂ = eqToHom q₁ ≫ X') (v : 𝟙_ C ⟶ B₁.1)
      (p₁ : B₁.1 = B₁'.1) (p₂ : B₂.1 = B₂'.1),
      (v ≫ X.f) ≫ eqToHom p₂ = (v ≫ eqToHom p₁) ≫ X'.f := by
    intro B₁ B₁' B₂ B₂' X X' q₁ q₂ h v p₁ p₂
    subst q₁ q₂
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
    rw [h]
  refine key _ _ eb₁ eb₂ ?_ _ _ _
  exact whiskerLeft_associator_congr
    (appendIso s₁ zA q (spike (spike a r₀) c) (c₁ f₀))
    (appendIso σ₁ z₁ q (spike (spike a r₀) c) b₁)
    (appendIso s₂ (fun i => treeColour (U₂ (K₂.face (K₂.flip i)))) q (spike a (spike r₀ c))
      (c₂ f₂))
    (appendIso σ₂ z₂ q (spike a (spike r₀ c)) b₂) hPb hA hR hK eb₁ eb₂ ep₁ ey₁ ep₂ ey₂ nat₁ nat₂
    e₁ e₂ e

end ShortProofs.TuraevViroExtended
