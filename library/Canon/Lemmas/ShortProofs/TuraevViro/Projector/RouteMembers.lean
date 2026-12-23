/-
The coefficients of a route as sums over the members at its vertices.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StarScope
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.WalkConjugation
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.WalkReduction

/-!
# Members along a route

A conjugation has a family of members at every vertex of a link.  The sum over a member at every
vertex of a simple route, or of a closed one, of the products of the coefficients along the darts
is the coefficient of the conjugated tree.  A disc of the link inside a closed route backwards
around a fan becomes, by the insertion of a backtrack, a morphism from the empty word to the word
of the fan.

## Main definitions

* `LinkData.Conjugation.dartCoeff`: the coefficient of a dart at a choice of members.

## Main results

* `LinkData.Conjugation.sum_members_eq_treeCoeff`: open routes.
* `LinkData.Conjugation.sum_members_eq_treeCoeff_closed`: closed routes.
* `IsDiscLink.turn`: the disc at the first edge of a fan.
* `LinkData.Sweeps.exists_insert_comp`, `exists_fan_insert`: the morphism into the word of a fan.
-/

universe w v u uJ uI uT uX uM

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Route

namespace LinkData

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {U : Type} [DecidableEq U] {J : Type uJ} [Fintype J]
  {I : Type uI} [Fintype I] [DecidableEq I] {T : Type uT} {D : LinkData k C U J I T}

/-- A colouring gives the colour at the end of a route. -/
theorem agree_last : ∀ {p a : U} {γ : Route U p a} {b c : J} {x : D.Lab γ b c}
    {g : (U → J) × (Sym2 U → I)}, D.Agree γ x g → g.1 a = c
  | _, _, _, _, _, .nil _ _, _, h => h
  | _, _, _, _, _, .cons _ _ _, _, h => agree_last h.2.2

namespace Conjugation

variable {κ : C} (G : D.Conjugation κ) (g g' : (U → J) × (Sym2 U → I))

open Classical in
/-- The coefficient of a dart at a choice of a member at every vertex of some set. -/
def dartCoeff {A : Finset U} (s : ∀ u : A, G.Idx u (g.1 u) (g'.1 u)) (d : U × U) : k :=
  if h : d.1 ∈ A ∧ d.2 ∈ A then
    G.coeff (s ⟨d.1, h.1⟩) (s ⟨d.2, h.2⟩) (g.2 s(d.2, d.1)) (g'.2 s(d.2, d.1))
  else 1

variable {g g'} {M : Type uM} [AddCommGroup M] [Module k M]

/-- **The members along a simple route** sum to the coefficient of its conjugated tree. -/
theorem sum_members_eq_treeCoeff {p a : U} {γ : Route U p a} (hγ : γ.verts.Nodup) {A : Finset U}
    (hA : A = γ.verts.toFinset) {DD : Finset (U × U)} (hD : DD = γ.darts.toFinset)
    {x : D.Lab γ (g.1 p) (g.1 a)} (hx : D.Agree γ x g)
    {x' : D.Lab γ (g'.1 p) (g'.1 a)} (hx' : D.Agree γ x' g')
    (F : G.Idx p (g.1 p) (g'.1 p) → G.Idx a (g.1 a) (g'.1 a) → M) :
    (∏ u ∈ A, D.dim (g'.1 u)) • ∑ s : ∀ u : A, G.Idx u (g.1 u) (g'.1 u),
        (∏ d ∈ DD, G.dartCoeff g g' s d) •
          F (s ⟨p, hA ▸ List.mem_toFinset.2 γ.head_mem⟩)
            (s ⟨a, hA ▸ List.mem_toFinset.2 γ.last_mem⟩) =
      (D.dim (g'.1 p) * D.dim (g'.1 a)) •
        ∑ β, ∑ α, G.treeCoeff γ x x' β α • F β α := by
  classical
  subst hA hD
  induction γ with
  | nil u =>
    let _ : Unique ↥(Route.nil u).verts.toFinset :=
      ⟨⟨⟨u, List.mem_toFinset.2 (Route.nil u).head_mem⟩⟩, fun w => Subtype.ext <| by
        simpa [verts] using w.2⟩
    rw [Fintype.sum_equiv (Equiv.piUnique fun w : ↥(Route.nil u).verts.toFinset =>
      G.Idx w (g.1 w) (g'.1 w)) _ (fun ε => F ε ε) fun s => by simp [darts]; rfl]
    cases x
    cases x'
    rw [show ∏ w ∈ (Route.nil u).verts.toFinset, D.dim (g'.1 w) = D.dim (g'.1 u) by simp [verts],
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.smul_sum]
    refine Eq.symm ((Finset.sum_eq_single β (fun α _ hα => ?_)
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_)
    · rw [treeCoeff, if_neg (Ne.symm hα), zero_smul, smul_zero]
    · rw [treeCoeff, if_pos rfl, smul_smul, mul_assoc, mul_inv_cancel₀ (D.dim_ne_zero _), mul_one]
  | @cons u a v γ ih =>
    cases x with | cons c i y => ?_
    cases x' with | cons c' i' y' => ?_
    obtain rfl := D.agree_head hx.2.2
    obtain rfl := D.agree_head hx'.2.2
    have hv : v ∉ γ.verts := (List.nodup_cons.1 hγ).1
    have hd : (v, u) ∉ γ.darts := fun h => hv (Route.mem_verts_of_mem_darts h).1
    let X : U → Type _ := fun w => G.Idx w (g.1 w) (g'.1 w)
    let e : (∀ w : ↥(Route.cons v γ).verts.toFinset, X w) ≃
        X v × ∀ w : ↥γ.verts.toFinset, X w :=
      { toFun := fun s => (s ⟨v, by simp [verts]⟩, fun w => s ⟨w.1, by
          have := w.2
          simp only [List.mem_toFinset, verts, List.mem_cons] at this ⊢
          exact Or.inr this⟩)
        invFun := fun q w => if h : w.1 = v then h.symm ▸ q.1 else q.2 ⟨w.1, by
          have := w.2
          simp only [List.mem_toFinset, verts, List.mem_cons] at this ⊢
          exact this.resolve_left h⟩
        left_inv := fun s => funext fun ⟨w, hw⟩ => by
          by_cases h : w = v
          · subst h
            simp
          · simp [h]
        right_inv := fun q => Prod.ext (by simp) (funext fun ⟨w, hw⟩ => by
          have h : w ≠ v := fun h => hv (h ▸ List.mem_toFinset.1 hw)
          simp [h]) }
    rw [Fintype.sum_equiv e _ (fun q : X v × ∀ w : ↥γ.verts.toFinset, X w =>
      (∏ d ∈ γ.darts.toFinset, G.dartCoeff g g' q.2 d) •
        (G.coeff q.1 (q.2 ⟨u, List.mem_toFinset.2 γ.head_mem⟩) i.1 i'.1 •
          F q.1 (q.2 ⟨a, List.mem_toFinset.2 γ.last_mem⟩))) fun s => ?_]
    · rw [show (Route.cons v γ).verts.toFinset = insert v γ.verts.toFinset by simp [verts],
        Finset.prod_insert (by simpa using hv), Fintype.sum_prod_type, mul_smul,
        Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [ih (List.nodup_cons.1 hγ).2 hx.2.2 hx'.2.2 fun ε α => G.coeff β ε i.1 i'.1 • F β α,
        Finset.sum_comm]
      simp only [treeCoeff, Finset.smul_sum, smul_smul, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ε _ => ?_
      congr 1
      ring
    · rw [smul_smul]
      congr 1
      rw [show (Route.cons v γ).darts.toFinset = insert (v, u) γ.darts.toFinset by simp [darts],
        Finset.prod_insert (by simpa using hd), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun d hd => ?_
        have hm := Route.mem_verts_of_mem_darts (List.mem_toFinset.1 hd)
        rw [dartCoeff, dartCoeff, dif_pos ⟨by simp [verts, hm.1], by simp [verts, hm.2]⟩,
          dif_pos ⟨List.mem_toFinset.2 hm.1, List.mem_toFinset.2 hm.2⟩]
        rfl
      · rw [dartCoeff, dif_pos ⟨by simp [verts], by simp [verts, γ.head_mem]⟩, hx.2.1, hx'.2.1]
        rfl

/-- **The members along a closed route** sum to the diagonal coefficients of its conjugated
tree. -/
theorem sum_members_eq_treeCoeff_closed {u a : U} {γ₀ : Route U u a} (hγ : γ₀.verts.Nodup)
    {A : Finset U} (hA : A = γ₀.verts.toFinset) {DD : Finset (U × U)}
    (hD : DD = (Route.cons a γ₀).darts.toFinset)
    {x : D.Lab (Route.cons a γ₀) (g.1 a) (g.1 a)} (hx : D.Agree (Route.cons a γ₀) x g)
    {x' : D.Lab (Route.cons a γ₀) (g'.1 a) (g'.1 a)} (hx' : D.Agree (Route.cons a γ₀) x' g')
    (F : G.Idx a (g.1 a) (g'.1 a) → M) :
    (∏ w ∈ A, D.dim (g'.1 w)) • ∑ s : ∀ w : A, G.Idx w (g.1 w) (g'.1 w),
        (∏ d ∈ DD, G.dartCoeff g g' s d) • F (s ⟨a, hA ▸ List.mem_toFinset.2 γ₀.last_mem⟩) =
      D.dim (g'.1 a) • ∑ α, G.treeCoeff (Route.cons a γ₀) x x' α α • F α := by
  classical
  subst hA hD
  cases x with | cons c i y => ?_
  cases x' with | cons c' i' y' => ?_
  obtain rfl := D.agree_head hx.2.2
  obtain rfl := D.agree_head hx'.2.2
  have hd : (a, u) ∉ γ₀.darts := by
    clear * - hγ
    suffices h : ∀ {q b : U} (γ : Route U q b), γ.verts.Nodup → ∀ d ∈ γ.darts, d.1 ≠ b from
      fun hd => h γ₀ hγ _ hd rfl
    intro q b γ
    induction γ with
    | nil => simp [darts]
    | cons v γ ih =>
      intro hn d hd e
      rcases List.mem_cons.1 hd with rfl | hd
      · subst e
        exact (List.nodup_cons.1 hn).1 γ.last_mem
      · exact ih (List.nodup_cons.1 hn).2 d hd e
  have h := G.sum_members_eq_treeCoeff hγ rfl rfl hx.2.2 hx'.2.2
    fun ε α => G.coeff α ε i.1 i'.1 • F α
  refine Eq.trans (congrArg _ (Finset.sum_congr rfl fun s _ => ?_)) (h.trans ?_)
  · rw [smul_smul]
    congr 1
    rw [show (Route.cons a γ₀).darts.toFinset = insert (a, u) γ₀.darts.toFinset by simp [darts],
      Finset.prod_insert (by simpa using hd), mul_comm, dartCoeff,
      dif_pos ⟨by simp [γ₀.last_mem], by simp [γ₀.head_mem]⟩, hx.2.1, hx'.2.1]
  · rw [Finset.sum_comm]
    simp only [treeCoeff, Finset.smul_sum, smul_smul, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ε _ => ?_
    congr 1
    ring

end Conjugation

variable [MonoidalPreadditive C] [MonoidalLinear k C]

open Classical in
/-- **Inserting a backtrack and sweeping**: some morphism from the empty word carries its trees
to the trees of the closed route, each with the sum over the colourings that agree with it of the
dimension at the turn times the weight. -/
theorem Sweeps.exists_insert_comp [Fintype U] [DecidableEq T] {x₀ x₁ : U} {γ' : Route U x₁ x₀}
    {R : Finset T} (h : D.Sweeps γ' (Route.cons x₁ (Route.nil x₀)) R)
    (η : 𝟙_ C ⟶ D.edgeObj x₁ x₀ ⊗ D.edgeObj x₀ x₁)
    (hη : ∀ a, (λ_ (D.vertexObj x₀ a)).inv ≫ η ▷ D.vertexObj x₀ a ≫ (α_ _ _ _).hom =
      ∑ c, D.dim c • ∑ i ∈ D.states x₀ x₁ a c,
        D.node x₁ x₀ c a i ≫ D.edgeObj x₁ x₀ ◁ D.node x₀ x₁ a c i) :
    ∃ T₀ : D.word (Route.nil x₀) ⟶ D.word (Route.cons x₀ γ'),
      ∀ (g₀ : (U → J) × (Sym2 U → I)) (a : J),
        D.tree (Route.nil x₀) (Lab.nil x₀ a : D.Lab (Route.nil x₀) a a) ≫
            T₀ ▷ D.vertexObj x₀ a =
          ∑ z : D.Lab (Route.cons x₀ γ') a a,
            (∑ g ∈ D.extensions (Route.cons x₁ (Route.nil x₀)) R g₀,
              D.agreeInd (Route.cons x₀ γ') g z *
                (D.dim (g.1 x₁) * D.sweepWeight (Route.cons x₁ (Route.nil x₀)) R g)) •
              D.tree (Route.cons x₀ γ') z := by
  obtain ⟨T₁, hT₁⟩ := h.exists_tree_comp
  refine ⟨η ≫ D.edgeObj x₁ x₀ ◁ ((ρ_ (D.edgeObj x₀ x₁)).inv ≫ T₁), fun g₀ a => ?_⟩
  have h1 : D.tree (Route.nil x₀) (Lab.nil x₀ a : D.Lab (Route.nil x₀) a a) ≫
      (η ≫ D.edgeObj x₁ x₀ ◁ ((ρ_ (D.edgeObj x₀ x₁)).inv ≫ T₁)) ▷ D.vertexObj x₀ a =
      ((λ_ (D.vertexObj x₀ a)).inv ≫ η ▷ D.vertexObj x₀ a ≫ (α_ _ _ _).hom) ≫
        D.edgeObj x₁ x₀ ◁ (D.edgeObj x₀ x₁ ◁ (λ_ (D.vertexObj x₀ a)).inv ≫ (α_ _ _ _).inv ≫
          T₁ ▷ D.vertexObj x₀ a) ≫ (α_ _ _ _).inv := by
    simp only [tree, word, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    monoidal
  refine h1.trans ?_
  rw [hη, ← (labConsEquiv γ' a a).symm.sum_comp, Fintype.sum_sigma]
  simp only [Preadditive.sum_comp, Linear.smul_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type, Finset.smul_sum,
    ← Finset.sum_coe_sort (D.states x₀ x₁ a c)]
  let e : D.states x₀ x₁ a c ≃ D.states x₁ x₀ c a :=
    Equiv.subtypeEquivRight fun i => by rw [D.states_comm]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : (D.node x₁ x₀ c a i ≫ D.edgeObj x₁ x₀ ◁ D.node x₀ x₁ a c i) ≫
      D.edgeObj x₁ x₀ ◁ (D.edgeObj x₀ x₁ ◁ (λ_ (D.vertexObj x₀ a)).inv ≫ (α_ _ _ _).inv ≫
        T₁ ▷ D.vertexObj x₀ a) ≫ (α_ _ _ _).inv =
      D.node x₁ x₀ c a i ≫ D.edgeObj x₁ x₀ ◁
        (D.tree (Route.cons x₁ (Route.nil x₀))
          (Lab.cons a i (Lab.nil x₀ a) : D.Lab (Route.cons x₁ (Route.nil x₀)) c a) ≫
            T₁ ▷ D.vertexObj x₀ a) ≫ (α_ _ _ _).inv := by
    simp only [tree, word, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h2, hT₁ g₀ c a]
  simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun y _ => congrArg₂ (· • ·) ?_ rfl
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [labConsEquiv, Equiv.coe_fn_symm_mk, e]
  unfold agreeInd
  simp only [Agree]
  by_cases hy : D.Agree γ' y g
  · have hc := D.agree_head hy
    by_cases hg : g.1 x₀ = a ∧ g.2 s(x₁, x₀) = i.1
    · simp [hy, hg, hc, Sym2.eq_swap (a := x₀) (b := x₁)]
    · have h₁ : ¬(g.1 x₁ = c ∧ g.2 s(x₀, x₁) = i.1 ∧ g.1 x₀ = a) := fun h =>
        hg ⟨h.2.2, Sym2.eq_swap ▸ h.2.1⟩
      have h₂ : ¬(g.1 x₀ = a ∧ g.2 s(x₁, x₀) = i.1 ∧ D.Agree γ' y g) := fun h =>
        hg ⟨h.1, h.2.1⟩
      simp [h₁, h₂]
  · simp [hy]

end LinkData

variable {U : Type} [DecidableEq U] {T : Type uT} {corners : T → Fin 3 → U} {R : Finset T}

/-- **The disc at the first edge of a fan**: inside the closed route backwards around a fan, it is
a disc between the first edge of the fan, backwards, and the rest of the fan. -/
theorem IsDiscLink.turn {x₀ x₁ : U} {γ : Route U x₀ x₀}
    (h : IsDiscLink corners R γ (Route.nil x₀)) {γ' : Route U x₁ x₀} (hγ' : γ'.verts.Nodup)
    (hperm : γ.darts.Perm ((Route.cons x₀ γ').darts.map Prod.swap)) :
    IsDiscLink corners R (Route.cons x₁ (Route.nil x₀)) γ' := by
  refine ⟨h.corners_injective, h.side_unique, fun d => ?_, ?_, hγ', by simp [Route.darts],
    h.connected, h.euler⟩
  · rw [← h.boundary d]
    simp only [Route.darts, List.not_mem_nil, or_false, List.mem_cons, hperm.mem_iff,
      List.map_cons, Prod.swap_prod_mk, List.mem_map]
    refine or_congr Iff.rfl ⟨fun hd => ⟨d.swap, hd, Prod.swap_swap d⟩, ?_⟩
    rintro ⟨e, he, rfl⟩
    rwa [Prod.swap_swap]
  · have hn := h.nodup
    simp only [Route.darts, List.map_nil, List.append_nil] at hn
    simpa [Route.darts] using hperm.nodup_iff.1 hn

omit [DecidableEq U] in
/-- A closed route around a fan that visits no vertex twice starts with an edge. -/
theorem exists_eq_cons_of_darts_ne_nil {x₀ : U} {γ : Route U x₀ x₀} (h : γ.darts ≠ [])
    (hn : (γ.darts.map Prod.fst).Nodup) :
    ∃ (x₁ : U) (γ' : Route U x₁ x₀), γ = Route.cons x₀ γ' ∧ γ'.verts.Nodup := by
  have key : ∀ {p a : U} (γ : Route U p a), γ.verts = γ.darts.map Prod.fst ++ [a] := by
    intro p a γ
    induction γ with
    | nil => rfl
    | cons v γ ih => simp [Route.verts, Route.darts, ih]
  cases γ with
  | nil => exact absurd rfl h
  | @cons x₁ _ _ γ' =>
    refine ⟨x₁, γ', rfl, ?_⟩
    simp only [Route.darts, List.map_cons, List.nodup_cons] at hn
    rw [key γ', List.nodup_append]
    exact ⟨hn.2, List.nodup_singleton _, fun a ha b hb e =>
      hn.1 (by rw [List.mem_singleton.1 hb] at e; exact e ▸ ha)⟩

open TensorCat
open ShortProofs.TuraevViroRelative (StateIndex)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  [Fintype (SimpleClass C)]

open Classical in
/-- **The morphism into the word of a fan.**  If the tetrahedra at `p` form a disc inside the
closed route backwards around a fan, the forward fan starts with an edge, and some morphism from
the empty word carries its trees to the trees of the fan with the weights of the disc at its
first edge. -/
theorem exists_fan_insert {m : ℕ} {T : Type uT} (p : Fin m)
    (χ₀ : Fin m → Fin m → SimpleClass C) (σ₀ : Fin m → Fin m → Fin m → StateIndex k C)
    {corners : T → Fin 3 → Fin m}
    {R : Finset T} (hR : ∀ t ∈ R, Function.Injective ![p, corners t 0, corners t 1, corners t 2])
    {x₀ : Fin m} {γ γf : Route (Fin m) x₀ x₀} (h : IsDiscLink corners R γ (Route.nil x₀))
    (hperm : γ.darts.Perm (γf.darts.map Prod.swap)) (hn : (γf.darts.map Prod.fst).Nodup) :
    ∃ (x₁ : Fin m) (γ' : Route (Fin m) x₁ x₀), γf = Route.cons x₀ γ' ∧ γ'.verts.Nodup ∧
      IsDiscLink corners R (Route.cons x₁ (Route.nil x₀)) γ' ∧
      ∃ T₀ : (starLink k p χ₀ σ₀ corners R hR).word (Route.nil x₀) ⟶
          (starLink k p χ₀ σ₀ corners R hR).word (Route.cons x₀ γ'),
        ∀ (g₀ : (Fin m → SimpleClass C) × (Sym2 (Fin m) → StateIndex k C)) (a : SimpleClass C),
          (starLink k p χ₀ σ₀ corners R hR).tree (Route.nil x₀)
              (LinkData.Lab.nil x₀ a : (starLink k p χ₀ σ₀ corners R hR).Lab (Route.nil x₀) a a) ≫
              T₀ ▷ starObj p x₀ a =
            ∑ z : (starLink k p χ₀ σ₀ corners R hR).Lab (Route.cons x₀ γ') a a,
              (∑ g ∈ (starLink k p χ₀ σ₀ corners R hR).extensions
                  (Route.cons x₁ (Route.nil x₀)) R g₀,
                (starLink k p χ₀ σ₀ corners R hR).agreeInd (Route.cons x₀ γ') g z *
                  (PivotalCategoryB.scalarDim k (g.1 x₁).out *
                    (starLink k p χ₀ σ₀ corners R hR).sweepWeight
                      (Route.cons x₁ (Route.nil x₀)) R g)) •
                (starLink k p χ₀ σ₀ corners R hR).tree (Route.cons x₀ γ') z := by
  obtain ⟨x₁, γ', rfl, hγ'⟩ := exists_eq_cons_of_darts_ne_nil
    (fun e => h.ne_nil (List.Perm.eq_nil (by simpa [e] using hperm))) hn
  have hd := h.turn hγ' hperm
  refine ⟨x₁, γ', rfl, hγ', hd, ?_⟩
  obtain ⟨t, ht, i, hi⟩ := mem_sideDarts.1 ((hd.boundary (x₁, x₀)).1 (Or.inl List.mem_cons_self)).1
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hi
  have hne : ∀ j, p ≠ corners t j := fun j e => by
    have := hR t ht
    fin_cases j
    exacts [absurd (@this 0 1 e) (by decide), absurd (@this 0 2 e) (by decide),
      absurd (@this 0 3 e) (by decide)]
  have hi' : i ≠ i + 1 := by
    clear * - i
    revert i
    decide
  exact (hd.sweeps _ (isAcross_starLink k χ₀ σ₀ hR)).exists_insert_comp
    ((modelEdges k χ₀).dual (corners t i) (corners t (i + 1))
      ((h.corners_injective t ht).ne hi')).η
    fun a => starNode_insert k p χ₀ σ₀ (hne _) (hne _)
      ((h.corners_injective t ht).ne hi'.symm) a

end ShortProofs.TuraevViroExtended
