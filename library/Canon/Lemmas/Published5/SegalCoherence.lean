/-
The coherence of the tensor product in Segal form.
-/
import Canon.Published5.SegalAssociator

/-!
# The coherence of the tensor product in Segal form

The associativity isomorphism of a diagram of categories under `⟨m⟩` compares both bracketings of
the tensor product of three images of one object with the image under the sum. It follows that it
satisfies the pentagon identity. Under `⟨0⟩` it makes the objects over no label a monoidal category.

## Main definitions and results

* `Published5.GammaUnder.fold`: the tensor product of two morphisms to images of one object.
* `Published5.GammaUnder.associator_images`: the associativity isomorphism at images of one object.
* `Published5.GammaUnder.pentagon`: the pentagon identity.
* `Published5.GammaUnder.associator_splitZero`: the monoidal category of the objects over no label.
-/

universe v u

open CategoryTheory CategoryTheory.Prod HigherCat HigherCat.SegalDiagram

noncomputable section

namespace Published5.GammaUnder

/-- A map to `⟨3⟩` is determined by its components. -/
theorem triple_ext {m : SegalGamma} {f g : @Quiver.Hom SegalGamma _ m (3 : ℕ)}
    (h : ∀ i, f ≫ SegalGamma.segalMorphism 3 i = g ≫ SegalGamma.segalMorphism 3 i) : f = g := by
  have key : ∀ v w : Fin 4, (∀ i, (SegalGamma.segalMorphism 3 i).hom.toFun v =
    (SegalGamma.segalMorphism 3 i).hom.toFun w) → v = w := by decide
  exact SegalGamma.hom_ext fun j => key _ _ fun i =>
    congrArg (fun f : @Quiver.Hom SegalGamma _ m (1 : ℕ) => f.hom.toFun j) (h i)

section Diagram

variable {m : SegalGamma} {H : Under m ⥤ Cat.{v, u}} (hH : IsSegal H)
  {a b c ab bc abc : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (s₁ : GammaSplit a b ab)
  (s₂ : GammaSplit ab c abc) (s₃ : GammaSplit b c bc) (s₄ : GammaSplit a bc abc)

section Triple

variable {g : @Quiver.Hom SegalGamma _ m (3 : ℕ)} (ha : g ≫ SegalGamma.segalMorphism 3 0 = a)
  (hb : g ≫ SegalGamma.segalMorphism 3 1 = b) (hc : g ≫ SegalGamma.segalMorphism 3 2 = c)

/-- The map to `⟨3⟩` is determined by its components. -/
theorem associator_eq :
    haveI := isEquivalence_triple ha hb hc hH
    associator hH s₁ s₂ s₃ s₄ = (triple H ha hb hc).asEquivalence.congrLeft.inverse.preimageIso
      (leftIso ha hb hc hH s₁ s₂ ≪≫ (rightIso ha hb hc hH s₃ s₄).symm) := by
  have h := (exists_gammaTriple s₁ s₃ s₂ s₄).choose_spec
  obtain rfl : g = (exists_gammaTriple s₁ s₃ s₂ s₄).choose := triple_ext <|
    Fin.forall_fin_succ.2 ⟨ha.trans h.1.symm,
      Fin.forall_fin_two.2 ⟨hb.trans h.2.1.symm, hc.trans h.2.2.1.symm⟩⟩
  rfl

/-- At the components of an object over `⟨3⟩`, the isomorphism compares both bracketings with the
image of the object. -/
theorem associator_hom_app (W : H.obj (.mk g)) :
    (associator hH s₁ s₂ s₃ s₄).hom.app ((triple H ha hb hc).obj W) ≫
        (rightIso ha hb hc hH s₃ s₄).hom.app W = (leftIso ha hb hc hH s₁ s₂).hom.app W := by
  have := isEquivalence_triple ha hb hc hH
  have h : (triple H ha hb hc).asEquivalence.congrLeft.inverse.map (associator hH s₁ s₂ s₃ s₄).hom =
      (leftIso ha hb hc hH s₁ s₂ ≪≫ (rightIso ha hb hc hH s₃ s₄).symm).hom := by
    rw [associator_eq hH s₁ s₂ s₃ s₄ ha hb hc]
    exact Functor.map_preimage _ _
  exact (Iso.eq_comp_inv ((rightIso ha hb hc hH s₃ s₄).app W)).1 (NatTrans.congr_app h W)

end Triple

variable {k l : ℕ} {g : @Quiver.Hom SegalGamma _ m k} {x y z : @Quiver.Hom SegalGamma _ k (1 : ℕ)}

/-- The comparison of the tensor product of two images is the unit of the chosen inverse. -/
theorem tensorIso_heq (r : GammaSplit x y z) (s : GammaSplit a b ab) (hx : g ≫ x = a)
    (hy : g ≫ y = b) (e : g ≫ r.map = s.map) (W : H.obj (.mk g)) :
    haveI := isEquivalence_pair hH s
    (tensorIso hH r s hx hy).hom.app W ≍ (map H gammaFold s.fold_eq).map
      ((pair H s).asEquivalence.unitIso.inv.app ((map H r.map e).obj W)) := by
  rw [tensorIso]
  simp only [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- The comparison at an image. -/
theorem tensorIso_map_heq {q : @Quiver.Hom SegalGamma _ k l} {g' : @Quiver.Hom SegalGamma _ m l}
    (hq : g ≫ q = g') {x' y' z' : @Quiver.Hom SegalGamma _ l (1 : ℕ)} (r' : GammaSplit x' y' z')
    (r : GammaSplit x y z) (s : GammaSplit a b ab) (hx' : q ≫ x' = x) (hy' : q ≫ y' = y)
    (hx : g ≫ x = a) (hy : g ≫ y = b) (h₁ : g' ≫ x' = a) (h₂ : g' ≫ y' = b)
    (W : H.obj (.mk g)) :
    (tensorIso hH r' s h₁ h₂).hom.app ((map H q hq).obj W) ≍
      (tensorIso hH r s hx hy).hom.app W := by
  have e : g ≫ r.map = s.map := (r.comp g hx hy (comp_sum_eq r s hx hy)).map_eq s
  have e' : g' ≫ r'.map = s.map := (r'.comp g' h₁ h₂ (comp_sum_eq r' s h₁ h₂)).map_eq s
  have e'' : q ≫ r'.map = r.map := (r'.comp q hx' hy' (comp_sum_eq r' r hx' hy')).map_eq r
  refine (tensorIso_heq hH r' s h₁ h₂ e' _).trans (HEq.trans ?_
    (tensorIso_heq hH r s hx hy e W).symm)
  rw [← Functor.congr_obj (map_comp_map e'' hq e' e) W]
  rfl

section Images

variable {xy yz xyz : @Quiver.Hom SegalGamma _ k (1 : ℕ)} (r₁ : GammaSplit x y xy)
  (r₂ : GammaSplit xy z xyz) (r₃ : GammaSplit y z yz) (r₄ : GammaSplit x yz xyz)
  (hx : g ≫ x = a) (hy : g ≫ y = b) (hz : g ≫ z = c)

/-- At the images of one object, the isomorphism compares both bracketings with the image under the
sum. -/
theorem associator_images (W : H.obj (.mk g)) :
    (associator hH s₁ s₂ s₃ s₄).hom.app
        (((map H x hx).obj W, (map H y hy).obj W), (map H z hz).obj W) ≫
      (tensor hH s₄).map (𝟙 _ ×ₘ (tensorIso hH r₃ s₃ hy hz).hom.app W) ≫
        (tensorIso hH r₄ s₄ hx (comp_sum_eq r₃ s₃ hy hz)).hom.app W =
      (tensor hH s₂).map ((tensorIso hH r₁ s₁ hx hy).hom.app W ×ₘ 𝟙 _) ≫
        (tensorIso hH r₂ s₂ (comp_sum_eq r₁ s₁ hx hy) hz).hom.app W := by
  obtain ⟨q, h₀, h₁, h₂, -⟩ := exists_gammaTriple r₁ r₃ r₂ r₄
  have key {f f' : H.obj (.mk a)} {f₁ f₁' : H.obj (.mk b)} {f₂ f₂' : H.obj (.mk c)}
      {p p' : H.obj (.mk ab)} {q q' : H.obj (.mk bc)} {t t' : H.obj (.mk abc)} (e₀ : f = f')
      (e₁ : f₁ = f₁') (e₂ : f₂ = f₂') (e₃ : p = p') (e₄ : q = q') (e₅ : t = t')
      {i₁ : (tensor hH s₁).obj (f, f₁) ⟶ p} {i₁' : (tensor hH s₁).obj (f', f₁') ⟶ p'}
      (h₁ : i₁ ≍ i₁') {i₂ : (tensor hH s₂).obj (p, f₂) ⟶ t}
      {i₂' : (tensor hH s₂).obj (p', f₂') ⟶ t'} (h₂ : i₂ ≍ i₂')
      {i₃ : (tensor hH s₃).obj (f₁, f₂) ⟶ q} {i₃' : (tensor hH s₃).obj (f₁', f₂') ⟶ q'}
      (h₃ : i₃ ≍ i₃') {i₄ : (tensor hH s₄).obj (f, q) ⟶ t}
      {i₄' : (tensor hH s₄).obj (f', q') ⟶ t'} (h₄ : i₄ ≍ i₄')
      (h : (associator hH s₁ s₂ s₃ s₄).hom.app ((f, f₁), f₂) ≫
        (tensor hH s₄).map (𝟙 f ×ₘ i₃) ≫ i₄ = (tensor hH s₂).map (i₁ ×ₘ 𝟙 f₂) ≫ i₂) :
      (associator hH s₁ s₂ s₃ s₄).hom.app ((f', f₁'), f₂') ≫
        (tensor hH s₄).map (𝟙 f' ×ₘ i₃') ≫ i₄' = (tensor hH s₂).map (i₁' ×ₘ 𝟙 f₂') ≫ i₂' := by
    subst e₀ e₁ e₂ e₃ e₄ e₅
    obtain rfl := eq_of_heq h₁
    obtain rfl := eq_of_heq h₂
    obtain rfl := eq_of_heq h₃
    obtain rfl := eq_of_heq h₄
    exact h
  have ha : (g ≫ q) ≫ SegalGamma.segalMorphism 3 0 = a := by rw [Category.assoc, h₀, hx]
  have hb : (g ≫ q) ≫ SegalGamma.segalMorphism 3 1 = b := by rw [Category.assoc, h₁, hy]
  have hc : (g ≫ q) ≫ SegalGamma.segalMorphism 3 2 = c := by rw [Category.assoc, h₂, hz]
  have hab := comp_sum_eq split₁₂ s₁ ha hb
  have hbc := comp_sum_eq split₂₃ s₃ hb hc
  have h₁₂ := comp_sum_eq split₁₂ r₁ h₀ h₁
  have h₂₃ := comp_sum_eq split₂₃ r₃ h₁ h₂
  have e {u : @Quiver.Hom SegalGamma _ (3 : ℕ) (1 : ℕ)} {v : @Quiver.Hom SegalGamma _ k (1 : ℕ)}
      {w : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (h : q ≫ u = v) (h' : (g ≫ q) ≫ u = w)
      (h'' : g ≫ v = w) : (map H u h').obj ((map H q rfl).obj W) = (map H v h'').obj W :=
    Functor.congr_obj (map_comp_map h rfl h' h'') W
  exact key (e h₀ ha hx) (e h₁ hb hy) (e h₂ hc hz) (e h₁₂ hab _) (e h₂₃ hbc _)
    (e (comp_sum_eq split₁₂₃ r₂ h₁₂ h₂) (comp_sum_eq split₁₂₃ s₂ hab hc) _)
    (tensorIso_map_heq hH rfl split₁₂ r₁ s₁ h₀ h₁ hx hy ha hb W)
    (tensorIso_map_heq hH rfl split₁₂₃ r₂ s₂ h₁₂ h₂ _ hz hab hc W)
    (tensorIso_map_heq hH rfl split₂₃ r₃ s₃ h₁ h₂ hy hz hb hc W)
    (tensorIso_map_heq hH rfl split₁₂₃' r₄ s₄ h₀ h₂₃ hx _ ha hbc W)
    (associator_hom_app hH s₁ s₂ s₃ s₄ ha hb hc ((map H q rfl).obj W))

/-- The tensor product of two morphisms to images of one object, as a morphism to the image under
the sum. -/
def fold (r : GammaSplit x y z) (s : GammaSplit a b ab) (hx : g ≫ x = a) (hy : g ≫ y = b)
    {W : H.obj (.mk g)} {u : H.obj (.mk a)} {v : H.obj (.mk b)} (i : u ⟶ (map H x hx).obj W)
    (j : v ⟶ (map H y hy).obj W) :
    (tensor hH s).obj (u, v) ⟶ (map H z (comp_sum_eq r s hx hy)).obj W :=
  (tensor hH s).map (i ×ₘ j) ≫ (tensorIso hH r s hx hy).hom.app W

instance isIso_fold (r : GammaSplit x y z) (s : GammaSplit a b ab) (hx : g ≫ x = a)
    (hy : g ≫ y = b) {W : H.obj (.mk g)} {u : H.obj (.mk a)} {v : H.obj (.mk b)}
    (i : u ⟶ (map H x hx).obj W) (j : v ⟶ (map H y hy).obj W) [IsIso i] [IsIso j] :
    IsIso (fold hH r s hx hy i j) :=
  ((tensor hH s).mapIso ((asIso i).prod (asIso j)) ≪≫ (tensorIso hH r s hx hy).app W).isIso_hom

theorem map_fold (r : GammaSplit x y z) (s : GammaSplit a b ab) (hx : g ≫ x = a) (hy : g ≫ y = b)
    {W : H.obj (.mk g)} {u u' : H.obj (.mk a)} {v v' : H.obj (.mk b)} (p : u' ⟶ u) (q : v' ⟶ v)
    (i : u ⟶ (map H x hx).obj W) (j : v ⟶ (map H y hy).obj W) :
    (tensor hH s).map (p ×ₘ q) ≫ fold hH r s hx hy i j = fold hH r s hx hy (p ≫ i) (q ≫ j) := by
  rw [fold, fold, ← Category.assoc, ← Functor.map_comp]
  rfl

theorem associator_fold {W : H.obj (.mk g)} {u : H.obj (.mk a)} {v : H.obj (.mk b)}
    {w : H.obj (.mk c)} (i : u ⟶ (map H x hx).obj W) (j : v ⟶ (map H y hy).obj W)
    (l : w ⟶ (map H z hz).obj W) :
    (associator hH s₁ s₂ s₃ s₄).hom.app ((u, v), w) ≫
        fold hH r₄ s₄ hx _ i (fold hH r₃ s₃ hy hz j l) =
      fold hH r₂ s₂ _ hz (fold hH r₁ s₁ hx hy i j) l := by
  have e₁ : (tensor hH s₄).map (i ×ₘ fold hH r₃ s₃ hy hz j l) =
      (tensor hH s₄).map (i ×ₘ (tensor hH s₃).map (j ×ₘ l)) ≫
        (tensor hH s₄).map (𝟙 _ ×ₘ (tensorIso hH r₃ s₃ hy hz).hom.app W) := by
    rw [← Functor.map_comp]
    exact congrArg (fun p => (tensor hH s₄).map (p ×ₘ _)) (Category.comp_id i).symm
  have e₂ : (tensor hH s₂).map (fold hH r₁ s₁ hx hy i j ×ₘ l) =
      (tensor hH s₂).map ((tensor hH s₁).map (i ×ₘ j) ×ₘ l) ≫
        (tensor hH s₂).map ((tensorIso hH r₁ s₁ hx hy).hom.app W ×ₘ 𝟙 _) := by
    rw [← Functor.map_comp]
    exact congrArg (fun p => (tensor hH s₂).map (_ ×ₘ p)) (Category.comp_id l).symm
  have key {D : Type u} [Category.{v} D] {o₁ o₂ o₃ o₄ o₅ o₆ o₇ : D} {p : o₁ ⟶ o₂} {q : o₂ ⟶ o₃}
      {q' : o₁ ⟶ o₄} {p' : o₄ ⟶ o₃} {r : o₃ ⟶ o₅} {t : o₅ ⟶ o₆} {r' : o₄ ⟶ o₇} {t' : o₇ ⟶ o₆}
      (h₁ : q' ≫ p' = p ≫ q) (h₂ : p' ≫ r ≫ t = r' ≫ t') :
      p ≫ (q ≫ r) ≫ t = (q' ≫ r') ≫ t' := by
    rw [Category.assoc, ← Category.assoc p, ← h₁, Category.assoc, h₂, Category.assoc]
  exact (congrArg (fun p => _ ≫ p ≫ _) e₁).trans ((key
    ((associator hH s₁ s₂ s₃ s₄).hom.naturality (((i ×ₘ j) ×ₘ l) :
      ((u, v), w) ⟶ (((map H x hx).obj W, (map H y hy).obj W), (map H z hz).obj W)))
    (associator_images hH s₁ s₂ s₃ s₄ r₁ r₂ r₃ r₄ hx hy hz W)).trans
      (congrArg (· ≫ _) e₂.symm))

end Images

/-- A map to `⟨4⟩` with four prescribed components. -/
theorem exists_quadruple {a b c d ab abc abcd : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (s : GammaSplit a b ab) (t : GammaSplit ab c abc) (u : GammaSplit abc d abcd) :
    ∃ g : @Quiver.Hom SegalGamma _ m (4 : ℕ), g ≫ SegalGamma.segalMorphism 4 0 = a ∧
      g ≫ SegalGamma.segalMorphism 4 1 = b ∧ g ≫ SegalGamma.segalMorphism 4 2 = c ∧
      g ≫ SegalGamma.segalMorphism 4 3 = d := by
  have key : ∀ x y z w : Fin 2, ∀ xy : Fin 2, (x = 0 ∧ xy = y ∨ y = 0 ∧ xy = x) → ∀ xyz : Fin 2,
      (xy = 0 ∧ xyz = z ∨ z = 0 ∧ xyz = xy) → ∀ v : Fin 2,
      (xyz = 0 ∧ v = w ∨ w = 0 ∧ v = xyz) → ∀ v : Fin 5,
      (if x = 1 then 1 else if y = 1 then 2 else if z = 1 then 3 else if w = 1 then 4 else 0) = v →
      (SegalGamma.segalMorphism 4 0).hom.toFun v = x ∧
      (SegalGamma.segalMorphism 4 1).hom.toFun v = y ∧
      (SegalGamma.segalMorphism 4 2).hom.toFun v = z ∧
      (SegalGamma.segalMorphism 4 3).hom.toFun v = w := by decide
  have k := fun i : Fin m => key (a.hom.toFun i.succ) (b.hom.toFun i.succ) (c.hom.toFun i.succ)
    (d.hom.toFun i.succ) _ (s.values i.succ) _ (t.values i.succ) _ (u.values i.succ) _ rfl
  refine ⟨SegalGamma.ofFun fun i => if a.hom.toFun i.succ = 1 then 1 else
    if b.hom.toFun i.succ = 1 then 2 else if c.hom.toFun i.succ = 1 then 3 else
    if d.hom.toFun i.succ = 1 then 4 else 0, ?_, ?_, ?_, ?_⟩ <;>
    refine SegalGamma.hom_ext fun j => ?_
  · exact Fin.cases a.hom.map_point.symm (fun i => (k i).1) j
  · exact Fin.cases b.hom.map_point.symm (fun i => (k i).2.1) j
  · exact Fin.cases c.hom.map_point.symm (fun i => (k i).2.2.1) j
  · exact Fin.cases d.hom.map_point.symm (fun i => (k i).2.2.2) j

/-- The pentagon identity. -/
theorem pentagon {a b c d ab bc cd abc bcd abcd : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (s₁ : GammaSplit a b ab) (s₂ : GammaSplit b c bc) (s₃ : GammaSplit c d cd)
    (t₁ : GammaSplit ab c abc) (t₂ : GammaSplit a bc abc) (t₃ : GammaSplit bc d bcd)
    (t₄ : GammaSplit b cd bcd) (u₁ : GammaSplit abc d abcd) (u₂ : GammaSplit a bcd abcd)
    (u₃ : GammaSplit ab cd abcd) (f : H.obj (.mk a)) (g : H.obj (.mk b)) (h : H.obj (.mk c))
    (k : H.obj (.mk d)) :
    (tensor hH u₁).map ((associator hH s₁ t₁ s₂ t₂).hom.app ((f, g), h) ×ₘ 𝟙 k) ≫
        (associator hH t₂ u₁ t₃ u₂).hom.app ((f, (tensor hH s₂).obj (g, h)), k) ≫
          (tensor hH u₂).map (𝟙 f ×ₘ (associator hH s₂ t₃ s₃ t₄).hom.app ((g, h), k)) =
      (associator hH t₁ u₁ s₃ u₃).hom.app (((tensor hH s₁).obj (f, g), h), k) ≫
        (associator hH s₁ u₃ t₄ u₂).hom.app ((f, g), (tensor hH s₃).obj (h, k)) := by
  obtain ⟨G, rfl, rfl, rfl, rfl⟩ := exists_quadruple s₁ t₁ u₁
  have := hH G
  obtain ⟨W, ⟨e⟩⟩ := (inferInstance : Functor.EssSurj (Functor.pi' fun i : Fin 4 =>
    map H (a := G) (SegalGamma.segalMorphism 4 i) rfl)).mem_essImage
      (Fin.cons f (Fin.cons g (Fin.cons h (Fin.cons k finZeroElim))))
  let i₀ : f ≅ (map H (SegalGamma.segalMorphism 4 0) rfl).obj W :=
    (Pi.isoApp e 0).symm
  let i₁ : g ≅ (map H (SegalGamma.segalMorphism 4 1) rfl).obj W :=
    (Pi.isoApp e 1).symm
  let i₂ : h ≅ (map H (SegalGamma.segalMorphism 4 2) rfl).obj W :=
    (Pi.isoApp e 2).symm
  let i₃ : k ≅ (map H (SegalGamma.segalMorphism 4 3) rfl).obj W :=
    (Pi.isoApp e 3).symm
  let q₀₁ : @Quiver.Hom SegalGamma _ (4 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![1, 1, 0, 0]
  let q₁₂ : @Quiver.Hom SegalGamma _ (4 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![0, 1, 1, 0]
  let q₂₃ : @Quiver.Hom SegalGamma _ (4 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![0, 0, 1, 1]
  let q₀₂ : @Quiver.Hom SegalGamma _ (4 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![1, 1, 1, 0]
  let q₁₃ : @Quiver.Hom SegalGamma _ (4 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![0, 1, 1, 1]
  let q : @Quiver.Hom SegalGamma _ (4 : ℕ) (1 : ℕ) := SegalGamma.ofFun ![1, 1, 1, 1]
  let e₀₁ : GammaSplit (SegalGamma.segalMorphism 4 0) (SegalGamma.segalMorphism 4 1) q₀₁ :=
    GammaSplit.ofValues (by decide)
  let e₁₂ : GammaSplit (SegalGamma.segalMorphism 4 1) (SegalGamma.segalMorphism 4 2) q₁₂ :=
    GammaSplit.ofValues (by decide)
  let e₂₃ : GammaSplit (SegalGamma.segalMorphism 4 2) (SegalGamma.segalMorphism 4 3) q₂₃ :=
    GammaSplit.ofValues (by decide)
  let d₀₂ : GammaSplit q₀₁ (SegalGamma.segalMorphism 4 2) q₀₂ := GammaSplit.ofValues (by decide)
  let d₀₂' : GammaSplit (SegalGamma.segalMorphism 4 0) q₁₂ q₀₂ := GammaSplit.ofValues (by decide)
  let d₁₃ : GammaSplit q₁₂ (SegalGamma.segalMorphism 4 3) q₁₃ := GammaSplit.ofValues (by decide)
  let d₁₃' : GammaSplit (SegalGamma.segalMorphism 4 1) q₂₃ q₁₃ := GammaSplit.ofValues (by decide)
  let c₁ : GammaSplit q₀₂ (SegalGamma.segalMorphism 4 3) q := GammaSplit.ofValues (by decide)
  let c₂ : GammaSplit (SegalGamma.segalMorphism 4 0) q₁₃ q := GammaSplit.ofValues (by decide)
  let c₃ : GammaSplit q₀₁ q₂₃ q := GammaSplit.ofValues (by decide)
  have h₀₁ := comp_sum_eq e₀₁ s₁ rfl rfl
  have h₁₂ := comp_sum_eq e₁₂ s₂ rfl rfl
  have h₂₃ := comp_sum_eq e₂₃ s₃ rfl rfl
  have h₀₂ := comp_sum_eq d₀₂ t₁ h₀₁ rfl
  have h₁₃ := comp_sum_eq d₁₃ t₃ h₁₂ rfl
  let F₂₃ := fold hH e₂₃ s₃ rfl rfl i₂.hom i₃.hom
  let F₁₃ := fold hH d₁₃' t₄ rfl h₂₃ i₁.hom F₂₃
  let F := fold hH c₂ u₂ rfl h₁₃ i₀.hom F₁₃
  have : IsIso F₂₃ := isIso_fold ..
  have : IsIso F₁₃ := isIso_fold ..
  have key {D : Type u} [Category.{v} D] {o₁ o₂ o₃ o₄ o₅ o₆ : D} {p₁ : o₁ ⟶ o₂} {p₂ : o₂ ⟶ o₃}
      {p₃ : o₃ ⟶ o₄} {q₁ : o₁ ⟶ o₅} {q₂ : o₅ ⟶ o₄} {F : o₄ ⟶ o₆} (_ : IsIso F) {F₁ F₂ F₃ F₄}
      (e₁ : p₃ ≫ F = F₁) (e₂ : p₂ ≫ F₁ = F₂) (e₃ : p₁ ≫ F₂ = F₃) (e₄ : q₂ ≫ F = F₄)
      (e₅ : q₁ ≫ F₄ = F₃) : p₁ ≫ p₂ ≫ p₃ = q₁ ≫ q₂ := by
    rw [← cancel_mono F]
    simp only [Category.assoc, e₁, e₂, e₃, e₄, e₅]
  exact key (F := F) (isIso_fold ..)
    ((map_fold hH c₂ u₂ rfl h₁₃ _ _ _ _).trans (congrArg₂ (fold hH c₂ u₂ rfl h₁₃)
      (Category.id_comp _)
      (associator_fold hH s₂ t₃ s₃ t₄ e₁₂ d₁₃ e₂₃ d₁₃' rfl rfl rfl i₁.hom i₂.hom i₃.hom)))
    (associator_fold hH t₂ u₁ t₃ u₂ d₀₂' c₁ d₁₃ c₂ rfl h₁₂ rfl i₀.hom _ i₃.hom)
    ((map_fold hH c₁ u₁ h₀₂ rfl _ _ _ _).trans (congrArg₂ (fold hH c₁ u₁ h₀₂ rfl)
      (associator_fold hH s₁ t₁ s₂ t₂ e₀₁ d₀₂ e₁₂ d₀₂' rfl rfl rfl i₀.hom i₁.hom i₂.hom)
        (Category.id_comp _)))
    (associator_fold hH s₁ u₃ t₄ u₂ e₀₁ c₃ d₁₃' c₂ rfl rfl h₂₃ i₀.hom i₁.hom F₂₃)
    (associator_fold hH t₁ u₁ s₃ u₃ d₀₂ c₁ e₂₃ c₃ h₀₁ rfl rfl _ i₂.hom i₃.hom)

end Diagram

/-- The map from `⟨0⟩` to `⟨k⟩`. -/
abbrev fromZero (k : ℕ) : @Quiver.Hom SegalGamma _ (0 : ℕ) k := SegalGamma.ofFun ![]

theorem fromZero_comp {k l : ℕ} (f : @Quiver.Hom SegalGamma _ k l) : fromZero k ≫ f = fromZero l :=
  SegalGamma.hom_ext fun j => by
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact f.hom.map_point

/-- `⟨0⟩` is initial. -/
def underZero : SegalGamma ⥤ @Under SegalGamma _ (0 : ℕ) where
  obj k := .mk (fromZero k)
  map f := Under.homMk f (fromZero_comp f)

/-- The decomposition of the map from `⟨0⟩`. -/
def splitZero : GammaSplit (fromZero 1) (fromZero 1) (fromZero 1) where
  map := fromZero 2
  fst_eq := fromZero_comp _
  snd_eq := fromZero_comp _
  fold_eq := fromZero_comp _

section Zero

variable {H : @Under SegalGamma _ (0 : ℕ) ⥤ Cat.{v, u}} (hH : IsSegal H)

include hH in
theorem segalDiagram_underZero : SegalDiagram (underZero ⋙ H) := fun m => by
  have key {b : Fin m → @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)}
      (h : ∀ i, fromZero m ≫ SegalGamma.segalMorphism m i = b i) :
      (Functor.pi' fun i => map H (SegalGamma.segalMorphism m i) (h i)).IsEquivalence := by
    obtain rfl : _ = b := funext h
    exact hH _
  exact key fun i => fromZero_comp _

/-- The comparisons of the tensor product with the images agree. -/
theorem fold_splitZero {m : ℕ} {x y z : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (r : GammaSplit x y z)
    {W : (underZero ⋙ H).obj m} {u v : (underZero ⋙ H).obj (1 : ℕ)}
    (i : u ⟶ (gammaPr (underZero ⋙ H) x).obj W) (j : v ⟶ (gammaPr (underZero ⋙ H) y).obj W) :
    (segalDiagram_underZero hH).fold r i j =
      fold hH r splitZero (fromZero_comp x) (fromZero_comp y) i j := by
  have := (segalDiagram_underZero hH).isEquivalence_pair
  refine congrArg (_ ≫ ·) (eq_of_heq (HEq.trans ?_
    (tensorIso_heq hH r splitZero (fromZero_comp x) (fromZero_comp y) (fromZero_comp _) W).symm))
  have h (S : (underZero ⋙ H).obj (2 : ℕ)) : (segalDiagram_underZero hH).pairIso.hom.app S =
      (gammaPr (underZero ⋙ H) gammaFold).map
        ((SegalDiagram.pair (underZero ⋙ H)).asEquivalence.unitIso.inv.app S) :=
    (Category.id_comp _).trans (Category.comp_id _)
  simp only [splitIso, SegalDiagram.cmp, eqToHom_app, Iso.trans_hom, NatTrans.comp_app,
    eqToIso.hom, Iso.symm_hom, eqToIso.inv, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, h]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- **The objects over no label form a monoidal category with this associativity isomorphism.** -/
theorem associator_splitZero (x y z : H.obj (.mk (fromZero 1))) :
    letI : MonoidalCategory (H.obj (.mk (fromZero 1))) :=
      (segalDiagram_underZero hH).monoidalCategory
    (associator hH splitZero splitZero splitZero splitZero).hom.app ((x, y), z) =
      (MonoidalCategory.associator x y z).hom := by
  have hQ := segalDiagram_underZero hH
  let i := hQ.tripleIso₁ x y z
  let j := hQ.tripleIso₂ x y z
  let l := hQ.tripleIso₃ x y z
  refine (cancel_mono (hQ.foldIso split₁₂₃' i (hQ.foldIso split₂₃ j l)).hom).1 ?_
  refine Eq.trans ?_ (hQ.assocIso_fold split₁₂ split₂₃ split₁₂₃ split₁₂₃' i.hom j.hom l.hom).symm
  refine Eq.trans ?_ ((associator_fold hH splitZero splitZero splitZero splitZero split₁₂ split₁₂₃
    split₂₃ split₁₂₃' (fromZero_comp _) (fromZero_comp _) (fromZero_comp _) i.hom j.hom
    l.hom).trans ?_)
  · exact congrArg (_ ≫ ·) ((congrArg (hQ.fold split₁₂₃' i.hom)
      (fold_splitZero hH split₂₃ j.hom l.hom)).trans (fold_splitZero hH split₁₂₃' i.hom _))
  · exact ((congrArg (hQ.fold split₁₂₃ · l.hom) (fold_splitZero hH split₁₂ i.hom j.hom)).trans
      (fold_splitZero hH split₁₂₃ _ l.hom)).symm

end Zero

end Published5.GammaUnder

