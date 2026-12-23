import Canon.AlgebraicTopology.Quasicategory.Operad.Basic


open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace NatGammaTensor

section Elements
variable {C : Type} [Category.{0} C] {F : C ⥤ Type}

theorem eqToHom_val' {e e' : F.Elements} (h : e = e') :
    (eqToHom h).1 = eqToHom (congrArg Sigma.fst h) := by
  subst h; rfl

theorem elem_eq {e₀ e e' : F.Elements} (f : e₀ ⟶ e) (g : e₀ ⟶ e') (h : e.1 = e'.1)
    (hfg : f.1 ≫ eqToHom h = g.1) : e = e' := by
  obtain ⟨c, x⟩ := e
  obtain ⟨c', x'⟩ := e'
  obtain rfl : c = c' := h
  simp only [eqToHom_refl, Category.comp_id] at hfg
  have h1 := f.2
  have h2 := g.2
  rw [hfg] at h1
  exact Functor.Elements.ext _ _ rfl (by simpa using h1.symm.trans h2)

theorem eqToHom_sandwich {a b c d : C} (x : b ⟶ c) (p : a = b) (q : c = d) (r : d = c)
    (p' : a = b) : (eqToHom p ≫ x ≫ eqToHom q) ≫ eqToHom r = eqToHom p' ≫ x := by
  subst p q; simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

theorem simplex_eq {k : ℕ} (L L' : ComposableArrows F.Elements k)
    (hπ : L ⋙ CategoryOfElements.π F = L' ⋙ CategoryOfElements.π F)
    (h0 : L.obj 0 = L'.obj 0) : L = L' := by
  have hobj : ∀ i, L.obj i = L'.obj i := fun i =>
    elem_eq (L.map (homOfLE (Fin.zero_le i))) (eqToHom h0 ≫ L'.map (homOfLE (Fin.zero_le i)))
      (Functor.congr_obj hπ i) (by
        have := Functor.congr_hom hπ (homOfLE (Fin.zero_le i))
        simp only [Functor.comp_map] at this
        change (L.map _).1 = _ at this
        rw [this, CategoryOfElements.comp_val, eqToHom_val']
        exact eqToHom_sandwich _ _ _ _ _)
  refine CategoryTheory.Functor.ext hobj fun i j φ => (CategoryOfElements.π F).map_injective ?_
  have := Functor.congr_hom hπ φ
  simp only [Functor.comp_map] at this
  rw [this, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]

def liftSimplex {k : ℕ} (G : ComposableArrows C k) (e₀ : F.Elements) (h : e₀.1 = G.obj 0) :
    ComposableArrows F.Elements k where
  obj i := ⟨G.obj i, F.map (eqToHom h ≫ G.map (homOfLE (Fin.zero_le i))) e₀.2⟩
  map {i j} φ := ⟨G.map φ, by
    rw [← Functor.map_comp_apply, Category.assoc, ← G.map_comp]; rfl⟩
  map_id i := CategoryOfElements.ext _ _ _ (G.map_id i)
  map_comp φ ψ := CategoryOfElements.ext _ _ _ (G.map_comp φ ψ)

theorem liftSimplex_π {k : ℕ} (G : ComposableArrows C k) (e₀ : F.Elements)
    (h : e₀.1 = G.obj 0) : liftSimplex G e₀ h ⋙ CategoryOfElements.π F = G :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by
    exact (Category.comp_id _).symm.trans (Category.id_comp _).symm)

theorem liftSimplex_obj_zero {k : ℕ} (G : ComposableArrows C k) (e₀ : F.Elements)
    (h : e₀.1 = G.obj 0) : (liftSimplex G e₀ h).obj 0 = e₀ := by
  obtain ⟨c, x⟩ := e₀
  change (⟨G.obj 0, F.map (eqToHom h ≫ G.map (homOfLE (Fin.zero_le 0))) x⟩ : F.Elements) = _
  rw [show (homOfLE (Fin.zero_le (0 : Fin (k + 1)))) = 𝟙 _ from rfl, G.map_id,
    Category.comp_id]
  simp only at h
  generalize G.obj 0 = d at h ⊢
  subst h
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, id_apply]

def hornVertexZero (n : ℕ) : (Λ[n + 2, 0] : SSet.{0}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 0, by
    rw [mem_horn_iff_notMem_range]
    exact ⟨1, by simp only [ne_eq, one_ne_zero, not_false_eq_true], by
      rintro ⟨i, hi⟩
      change (0 : Fin (n + 3)) = 1 at hi
      simp only [zero_ne_one] at hi⟩⟩

def hornCone {n d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋d + 1⦌ :=
  ⟨stdSimplex.objMk ⟨Fin.cons 0 fun i => t.1 i, by
      intro a b hab
      induction a using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ a =>
        induction b using Fin.cases with
        | zero => exact absurd hab (by simp only [nonpos_iff_eq_zero, Fin.succ_ne_zero,
            not_false_eq_true])
        | succ b => simpa using stdSimplex.monotone_apply t.1 (Fin.succ_le_succ_iff.1 hab)⟩, by
    obtain ⟨j, hj, hr⟩ := (mem_horn_iff_notMem_range _ _).1 t.2
    rw [mem_horn_iff_notMem_range]
    refine ⟨j, hj, ?_⟩
    rintro ⟨i, hi⟩
    induction i using Fin.cases with
    | zero =>
      have hi' : (Fin.cons (0 : Fin (n + 3)) (fun i => t.1 i) : Fin (d + 2) → Fin (n + 3)) 0 = j :=
        hi
      exact hj (by simpa using hi'.symm)
    | succ i =>
      have hi' : (Fin.cons (0 : Fin (n + 3)) (fun i => t.1 i) : Fin (d + 2) → Fin (n + 3))
        i.succ = j := hi
      exact hr ⟨i, by simpa using hi'⟩⟩

variable (F) in
abbrev elemProj : uliftFunctor.{0}.obj (nerve F.Elements) ⟶ uliftFunctor.{0}.obj (nerve C) :=
  uliftFunctor.map (nerveMap (CategoryOfElements.π F))

theorem isCocartesianEdge_elemProj (e : (uliftFunctor.{0}.obj (nerve F.Elements)) _⦋1⦌) :
    IsCocartesianEdge (elemProj F) e := by
  intro n σ τ _ sq
  obtain ⟨g, rfl⟩ := SSet.yonedaEquiv.symm.surjective τ
  let e₀ := (σ.app _ (hornVertexZero n)).down.obj 0
  have h : e₀.1 = g.down.obj 0 :=
    congrArg (fun φ => ((φ.app _ (hornVertexZero n)).down.obj 0 : C)) sq.w
  let s : (uliftFunctor.{0}.obj (nerve F.Elements)) _⦋n + 2⦌ :=
    ULift.up (liftSimplex g.down e₀ h)
  have hs : SSet.yonedaEquiv.symm s ≫ elemProj F = SSet.yonedaEquiv.symm g := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ULift.ext _ _ (liftSimplex_π _ _ _)
  refine ⟨⟨⟨SSet.yonedaEquiv.symm s, ?_, hs⟩⟩⟩
  ext m t
  induction m using Opposite.rec with | op m => ?_
  obtain ⟨d⟩ := m
  have ht : t = (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.δ 0).op (hornCone t) :=
    Subtype.ext (DFunLike.ext _ _ fun i => by
      change _ = (Fin.cons (0 : Fin (n + 3)) (fun i => t.1 i) : Fin (d + 2) → Fin (n + 3))
        ((SimplexCategory.δ (0 : Fin (d + 2))).toOrderHom i)
      simp only [SimplexCategory.δ, SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom_mk,
          OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply, Fin.zero_succAbove,
          Fin.cons_succ])
  have hp : Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s ≫ elemProj F = σ ≫ elemProj F := by
    rw [hs, sq.w]
  have key : (Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s).app _ (hornCone t) =
      σ.app _ (hornCone t) := by
    apply ULift.ext
    apply simplex_eq
    · exact congrArg (fun φ => (φ.app _ (hornCone t)).down) hp
    · have hv : (Λ[n + 2, 0] : SSet.{0}).map (⦋0⦌.const ⦋d + 1⦌ 0).op (hornCone t) =
          hornVertexZero n := Subtype.ext (DFunLike.ext _ _ fun i => by
            fin_cases i; rfl)
      have h1 := congrArg (fun x => x.down.obj 0) (σ.naturality_apply
        (⦋0⦌.const ⦋d + 1⦌ 0).op (hornCone t))
      simp only [hv] at h1
      refine Eq.trans ?_ h1
      exact liftSimplex_obj_zero _ _ _
  have n1 := NatTrans.naturality_apply (Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s)
    (SimplexCategory.δ (0 : Fin (d + 2))).op (hornCone t)
  have n2 := NatTrans.naturality_apply σ (SimplexCategory.δ (0 : Fin (d + 2))).op (hornCone t)
  show (Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm s).app _ t = σ.app _ t
  rw [ht, n1, n2, key]

end Elements


def push {X Y : FinPointed} (f : X ⟶ Y) (a : Fin X → ℕ) (j : Fin Y) : ℕ :=
  ∑ i : Fin X, if f.hom.toFun (some i) = some j then a i else 0

theorem push_id (X : FinPointed) (a : Fin X → ℕ) : push (𝟙 X) a = a := by
  funext j
  simp only [push, InducedCategory.id_hom, Pointed.Hom.id_toFun', id_eq, Option.some.injEq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem push_comp {X Y Z : FinPointed} (f : X ⟶ Y) (g : Y ⟶ Z) (a : Fin X → ℕ) :
    push (f ≫ g) a = push g (push f a) := by
  funext l
  have hn : g.hom.toFun none = none := g.hom.map_point
  simp only [push]
  have : ∀ k : Fin Y, (if g.hom.toFun (some k) = some l then
      ∑ i, (if f.hom.toFun (some i) = some k then a i else 0) else 0) =
      ∑ i, if g.hom.toFun (some k) = some l ∧ f.hom.toFun (some i) = some k then a i else 0 := by
    intro k
    split_ifs with h
    · exact Finset.sum_congr rfl fun i _ => by simp only [h, true_and]
    · exact (Finset.sum_eq_zero fun i _ => by simp only [h, false_and, ↓reduceIte]).symm
  rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if g.hom.toFun (f.hom.toFun (some i)) = some l then a i else 0) = _
  cases h : f.hom.toFun (some i) with
  | none => simp only [hn, reduceCtorEq, ↓reduceIte, and_false, Finset.sum_const_zero]
  | some k0 =>
    rw [Finset.sum_eq_single k0 (fun k _ hk => by simp only [Option.some.injEq, Ne.symm hk,
        and_false, ↓reduceIte]) (by simp only [Finset.mem_univ, not_true_eq_false, and_true,
        ite_eq_right_iff, IsEmpty.forall_iff])]
    simp only [and_true]

def natGamma : FinPointed ⥤ Type where
  obj X := Fin X → ℕ
  map f := TypeCat.ofHom (push f)
  map_id X := by ext a; exact congrFun (push_id X a) _
  map_comp f g := by ext a; exact congrFun (push_comp f g a) _

abbrev natTotal : SSet.{0} := uliftFunctor.{0}.obj (nerve natGamma.Elements)

abbrev natProj : natTotal ⟶ finPointedNerve.{0} := elemProj natGamma

abbrev natι : underlyingCategory natProj ⟶ natTotal :=
  pullback.fst natProj (const (X := Δ[0]) (finStarVertex.{0} 1))

def unitObj (a : ℕ) : natGamma.Elements := ⟨FinPointed.of 1, fun _ => a⟩

def pairObj (a b : ℕ) : natGamma.Elements := ⟨FinPointed.of 2, ![a, b]⟩

def total (e : natGamma.Elements) : ℕ := ∑ i, e.2 i

theorem total_unitObj (a : ℕ) : total (unitObj a) = a := by
  change ∑ _i : Fin 1, a = a
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_const,
      Finset.card_singleton, smul_eq_mul, one_mul]

theorem eq_unitObj (e : natGamma.Elements) (h : e.1 = FinPointed.of 1) :
    e = unitObj (total e) := by
  obtain ⟨X, a⟩ := e
  change X = (1 : ℕ) at h
  subst h
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i
  fin_cases i
  exact (Fin.sum_univ_one (a : Fin 1 → ℕ)).symm

abbrev natConst : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj ℕ

def constSimplex (e : natGamma.Elements) (k : SimplexCategoryᵒᵖ) : natTotal.obj k :=
  ULift.up ((Functor.const _).obj e)

def unitMap : natConst ⟶ natTotal where
  app k := TypeCat.ofHom fun a => constSimplex (unitObj a) k
  naturality _ _ _ := rfl

theorem fst_underlying (k : SimplexCategoryᵒᵖ) (u : (underlyingCategory natProj).obj k) :
    natι.app k u = constSimplex (unitObj (total ((natι.app k u).down.obj 0))) k := by
  have hc := congrArg (fun φ => (φ.app k u).down) (pullback.condition (f := natProj)
    (g := const (X := Δ[0]) (finStarVertex.{0} 1)))
  apply ULift.ext
  apply simplex_eq
  · exact hc
  · exact eq_unitObj _ (Functor.congr_obj hc 0)

abbrev edgeOf {x y : natGamma.Elements} (f : x ⟶ y) : natTotal _⦋1⦌ :=
  ULift.up (ComposableArrows.mk₁ f)

theorem edgeOf_app_zero {x y : natGamma.Elements} (f : x ⟶ y) {A : SSet.{0}}
    (k : SimplexCategoryᵒᵖ) (a : A.obj k) :
    (SSet.yonedaEquiv.symm (edgeOf f)).app k
      ((const (X := A) (stdSimplex.obj₀Equiv.symm 0) : A ⟶ Δ[1]).app k a) =
        constSimplex x k := by
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun i => rfl) (fun i j φ => ?_)
  exact (ComposableArrows.mk₁ f).map_id 0

theorem edgeOf_app_one {x y : natGamma.Elements} (f : x ⟶ y) {A : SSet.{0}}
    (k : SimplexCategoryᵒᵖ) (a : A.obj k) :
    (SSet.yonedaEquiv.symm (edgeOf f)).app k
      ((const (X := A) (stdSimplex.obj₀Equiv.symm 1) : A ⟶ Δ[1]).app k a) =
        constSimplex y k := by
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun i => rfl) (fun i j φ => ?_)
  exact (ComposableArrows.mk₁ f).map_id 1

theorem edgeOf_proj {x y : natGamma.Elements} (f : x ⟶ y) :
    natProj.app _ (edgeOf f) = ULift.up (ComposableArrows.mk₁ f.1) :=
  ULift.ext _ _ (nerveMap_app_mk₁ (CategoryOfElements.π natGamma) f)

def under : underlyingCategory natProj ⟶ natConst where
  app k := TypeCat.ofHom fun u => total ((natι.app k u).down.obj 0)
  naturality k k' θ := by
    ext u
    change total ((natι.app k' ((underlyingCategory natProj).map θ u)).down.obj 0)
      = total ((natι.app k u).down.obj 0)
    rw [NatTrans.naturality_apply, fst_underlying k u]
    exact total_unitObj _

theorem natι_eq : natι = under ≫ unitMap := by
  ext k u
  exact fst_underlying k u

def inc : natConst ⟶ underlyingCategory natProj :=
  pullback.lift unitMap (stdSimplex.isTerminalObj₀.from _) (by ext k x; rfl)

theorem under_inc (a : ℕ) : under.app (op ⦋0⦌) (inc.app (op ⦋0⦌) a) = a := by
  change total ((natι.app _ (inc.app _ a)).down.obj 0) = a
  rw [← NatTrans.comp_app_apply, inc, pullback.lift_fst]
  exact total_unitObj a

def pairMap : natConst ⊗ natConst ⟶ natTotal where
  app k := TypeCat.ofHom fun x => constSimplex (pairObj x.1 x.2) k
  naturality _ _ _ := rfl

def addMap : natConst ⊗ natConst ⟶ natConst where
  app _ := TypeCat.ofHom fun (x : ℕ × ℕ) => x.1 + x.2
  naturality _ _ _ := rfl

def tensorMap : natConst ⊗ natConst ⟶ underlyingCategory natProj :=
  pullback.lift (addMap ≫ unitMap) (stdSimplex.isTerminalObj₀.from _) (by ext k x; rfl)

theorem tensorMap_eq : tensorMap = addMap ≫ inc :=
  pullback.hom_ext (by rw [tensorMap, pullback.lift_fst, Category.assoc, inc, pullback.lift_fst])
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

def transMap (ε : ℕ → ℕ → natTotal _⦋1⦌) : (natConst ⊗ natConst) ⊗ Δ[1] ⟶ natTotal where
  app k := TypeCat.ofHom fun x =>
    (SSet.yonedaEquiv.symm (ε ((fst (natConst ⊗ natConst) Δ[1] ≫ fst _ _).app k x)
      ((fst (natConst ⊗ natConst) Δ[1] ≫ snd _ _).app k x))).app k
      ((snd (natConst ⊗ natConst) Δ[1]).app k x)
  naturality k k' θ := by
    ext x
    have h1 := NatTrans.naturality_apply (fst (natConst ⊗ natConst) Δ[1] ≫ fst _ _) θ x
    have h2 := NatTrans.naturality_apply (fst (natConst ⊗ natConst) Δ[1] ≫ snd _ _) θ x
    have h3 := NatTrans.naturality_apply (snd (natConst ⊗ natConst) Δ[1]) θ x
    change (SSet.yonedaEquiv.symm (ε _ _)).app k' _ = natTotal.map θ _
    erw [h1, h2, h3]
    exact NatTrans.naturality_apply _ θ _

def objMap (o : ℕ → ℕ → natGamma.Elements) : natConst ⊗ natConst ⟶ natTotal where
  app k := TypeCat.ofHom fun (x : ℕ × ℕ) => constSimplex (o x.1 x.2) k
  naturality _ _ _ := rfl

theorem transMap_zero {src tgt : ℕ → ℕ → natGamma.Elements} (φ : ∀ a b, src a b ⟶ tgt a b) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ transMap (fun a b => edgeOf (φ a b)) =
      objMap src := by
  ext k x
  exact edgeOf_app_zero (φ _ _) k x

theorem transMap_one {src tgt : ℕ → ℕ → natGamma.Elements} (φ : ∀ a b, src a b ⟶ tgt a b) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ transMap (fun a b => edgeOf (φ a b)) =
      objMap tgt := by
  ext k x
  exact edgeOf_app_one (φ _ _) k x

theorem transMap_proj {src tgt : ℕ → ℕ → natGamma.Elements} (φ : ∀ a b, src a b ⟶ tgt a b)
    {m n : ℕ} (g : FinPointed.of m ⟶ FinPointed.of n)
    (hg : ∀ a b, natProj.app _ (edgeOf (φ a b)) = finStarEdge g) :
    transMap (fun a b => edgeOf (φ a b)) ≫ natProj =
      snd _ _ ≫ SSet.yonedaEquiv.symm (finStarEdge g) := by
  have h (a b : ℕ) : SSet.yonedaEquiv.symm (edgeOf (φ a b)) ≫ natProj =
      SSet.yonedaEquiv.symm (finStarEdge g) := by
    rw [yonedaEquiv_symm_comp, hg]
  ext k x
  exact congrArg (fun f => f.app k ((snd (natConst ⊗ natConst) Δ[1]).app k x)) (h _ _)

theorem lift_const_lift {A : SSet.{0}} (L : A ⟶ natConst ⊗ natConst) (v : Δ[1] _⦋0⦌) :
    lift (𝟙 A) (const v) ≫ lift (fst _ _ ≫ L) (snd _ _) = L ≫ lift (𝟙 _) (const v) := by
  ext : 1 <;> simp only [comp_lift, lift_fst_assoc, Category.id_comp, lift_snd, lift_fst,
      Category.comp_id, comp_const]

def CocartTransport {O A : SSet.{0}} (p : O ⟶ finPointedNerve.{0})
    (g : finPointedNerve.{0} _⦋1⦌) (F₀ F₁ : A ⟶ O) (H : A ⊗ Δ[1] ⟶ O) : Prop :=
  lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ H = F₀ ∧
    lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ H = F₁ ∧
    H ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm g ∧
    ∀ a : A _⦋0⦌, IsCocartesianEdge p (SSet.yonedaEquiv (lift (const a) (𝟙 Δ[1]) ≫ H))

theorem transport {src tgt : ℕ → ℕ → natGamma.Elements} (φ : ∀ a b, src a b ⟶ tgt a b)
    {m n : ℕ} (g : FinPointed.of m ⟶ FinPointed.of n)
    (hg : ∀ a b, natProj.app _ (edgeOf (φ a b)) = finStarEdge g)
    {A : SSet.{0}} (L : A ⟶ natConst ⊗ natConst) :
    CocartTransport natProj (finStarEdge g) (L ≫ objMap src) (L ≫ objMap tgt)
      (lift (fst _ _ ≫ L) (snd _ _) ≫ transMap (fun a b => edgeOf (φ a b))) := by
  refine ⟨?_, ?_, ?_, fun _ => isCocartesianEdge_elemProj _⟩
  · rw [← Category.assoc, lift_const_lift, Category.assoc, transMap_zero]
  · rw [← Category.assoc, lift_const_lift, Category.assoc, transMap_one]
  · rw [Category.assoc, transMap_proj φ g hg, ← Category.assoc, lift_snd]

def fstHom (a b : ℕ) : pairObj a b ⟶ unitObj a :=
  ⟨FinPointed.proj 2 0, by
    funext j
    fin_cases j
    change push (FinPointed.proj 2 0) ![a, b] 0 = a
    simp only [push, FinPointed.proj, FinPointed.ofPartial, Fin.isValue,
        InducedCategory.homMk_hom, Option.bind_some, ite_eq_left_iff, reduceCtorEq, imp_false,
        Decidable.not_not, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.cons_val_zero]⟩

def sndHom (a b : ℕ) : pairObj a b ⟶ unitObj b :=
  ⟨FinPointed.proj 2 1, by
    funext j
    fin_cases j
    change push (FinPointed.proj 2 1) ![a, b] 0 = b
    simp only [push, FinPointed.proj, FinPointed.ofPartial, Fin.isValue,
        InducedCategory.homMk_hom, Option.bind_some, ite_eq_left_iff, reduceCtorEq, imp_false,
        Decidable.not_not, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]⟩

def addHom (a b : ℕ) : pairObj a b ⟶ unitObj (a + b) :=
  ⟨FinPointed.ofPartial (m := 2) (n := 1) fun _ => some 0, by
    funext j
    fin_cases j
    change push (FinPointed.ofPartial (m := 2) (n := 1) fun _ => some 0) ![a, b] 0 = a + b
    simp only [push, FinPointed.ofPartial, Fin.isValue, InducedCategory.homMk_hom,
        Option.bind_some, ↓reduceIte, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]⟩

abbrev underPair : underlyingCategory natProj ⊗ underlyingCategory natProj ⟶
    natConst ⊗ natConst :=
  lift (fst _ _ ≫ under) (snd _ _ ≫ under)


def natPair : underlyingCategory natProj ⊗ underlyingCategory natProj ⟶ natTotal :=
  underPair ≫ objMap pairObj

def natTensor : underlyingCategory natProj ⊗ underlyingCategory natProj ⟶
    underlyingCategory natProj :=
  underPair ≫ tensorMap

theorem transport_fst : ∃ H, CocartTransport natProj (finStarEdge (FinPointed.proj 2 0)) natPair
    (fst _ _ ≫ natι) H := ⟨_, by
  have h := transport fstHom (FinPointed.proj 2 0) (fun a b => edgeOf_proj _) underPair
  convert h using 1
  all_goals first | rfl | (rw [natι_eq]; ext k x; rfl)⟩

theorem transport_snd : ∃ H, CocartTransport natProj (finStarEdge (FinPointed.proj 2 1)) natPair
    (snd _ _ ≫ natι) H := ⟨_, by
  have h := transport sndHom (FinPointed.proj 2 1) (fun a b => edgeOf_proj _) underPair
  convert h using 1
  all_goals first | rfl | (rw [natι_eq]; ext k x; rfl)⟩

theorem transport_tensor : ∃ H, CocartTransport natProj
    (finStarEdge (FinPointed.ofPartial (m := 2) (n := 1) fun _ => some 0)) natPair
    (natTensor ≫ natι) H := ⟨_, by
  have h := transport addHom (FinPointed.ofPartial (m := 2) (n := 1) fun _ => some 0)
    (fun a b => edgeOf_proj _) underPair
  convert h using 1
  all_goals first
    | rfl
    | (rw [natTensor, Category.assoc, tensorMap, pullback.lift_fst]; ext k x; rfl)⟩


theorem natTensor_apply (a b : ℕ) :
    natTensor.app (op ⦋0⦌) (inc.app _ a, inc.app _ b) = inc.app _ (a + b : ℕ) := by
  rw [natTensor, tensorMap_eq]
  change inc.app _ (Nat.add (under.app _ (inc.app _ a)) (under.app _ (inc.app _ b))) = _
  rw [under_inc, under_inc]
  rfl

theorem inc_injective : Function.Injective (inc.app (op ⦋0⦌)) := fun a b h => by
  rw [← under_inc a, ← under_inc b, h]

theorem swap_add : lift (snd _ _) (fst _ _) ≫ underPair ≫ addMap = underPair ≫ addMap := by
  ext k x
  exact Nat.add_comm _ _

theorem natTensor_comm : lift (snd _ _) (fst _ _) ≫ natTensor = natTensor := by
  rw [natTensor, tensorMap_eq, ← Category.assoc underPair, ← Category.assoc, swap_add]

theorem natTensor_ne_fst : natTensor ≠ fst _ _ := fun h => by
  have := congrArg (fun f => f.app (op ⦋0⦌) (inc.app _ (0 : ℕ), inc.app _ (1 : ℕ))) h
  simp only at this
  rw [natTensor_apply] at this
  exact Nat.succ_ne_zero 0 (inc_injective this)


theorem edge_app_vertex (E : natTotal _⦋1⦌) (i : Fin 2) {A : SSet.{0}}
    (k : SimplexCategoryᵒᵖ) (a : A.obj k) :
    (SSet.yonedaEquiv.symm E).app k
      ((const (X := A) (stdSimplex.obj₀Equiv.symm i) : A ⟶ Δ[1]).app k a) =
        constSimplex (E.down.obj i) k := by
  apply ULift.ext
  refine CategoryTheory.Functor.ext (fun j => rfl) (fun j j' φ => ?_)
  exact E.down.map_id i

theorem const_app_vertex {A X : SSet.{0}} (w : A _⦋0⦌) (t : X _⦋0⦌) :
    (const (X := X) w).app (op ⦋0⦌) t = w := by
  change A.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op w = w
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun j => Subsingleton.elim (α := Fin 1) _ _))]
  exact Functor.map_id_apply A _ w

theorem homotopy_vertex {A : SSet.{0}} (H : A ⊗ Δ[1] ⟶ natTotal) (F : A ⟶ natTotal)
    (i : Fin 2) (hF : lift (𝟙 A) (const (stdSimplex.obj₀Equiv.symm i)) ≫ H = F)
    (w : A _⦋0⦌) :
    F.app _ w = constSimplex
      ((SSet.yonedaEquiv (lift (const w) (𝟙 Δ[1]) ≫ H)).down.obj i) (op ⦋0⦌) := by
  have h := edge_app_vertex (SSet.yonedaEquiv (lift (const w) (𝟙 Δ[1]) ≫ H)) i (A := A)
    (op ⦋0⦌) w
  rw [Equiv.symm_apply_apply] at h
  rw [← h, ← hF]
  exact congrArg (fun z => H.app (op ⦋0⦌) z) (Prod.ext (const_app_vertex (X := Δ[1]) w
    ((const (stdSimplex.obj₀Equiv.symm i) : A ⟶ Δ[1]).app _ w)).symm rfl)

theorem homotopy_edge_proj {A : SSet.{0}} (H : A ⊗ Δ[1] ⟶ natTotal)
    (g : finPointedNerve.{0} _⦋1⦌) (hH : H ≫ natProj = snd _ _ ≫ SSet.yonedaEquiv.symm g)
    (w : A _⦋0⦌) : natProj.app _ (SSet.yonedaEquiv (lift (const w) (𝟙 Δ[1]) ≫ H)) = g := by
  rw [← yonedaEquiv_comp, Category.assoc, hH, lift_snd_assoc, Category.id_comp,
    Equiv.apply_symm_apply]

theorem hom_over {m n : ℕ} (g : FinPointed.of m ⟶ FinPointed.of n) {X Y : natGamma.Elements}
    (f : X ⟶ Y) (h0 : X.1 = FinPointed.of m) (h1 : Y.1 = FinPointed.of n)
    (hf : f.1 = eqToHom h0 ≫ g ≫ eqToHom h1.symm) :
    ∃ x : Fin m → ℕ, X = ⟨FinPointed.of m, x⟩ ∧ Y = ⟨FinPointed.of n, push g x⟩ := by
  obtain ⟨X1, x⟩ := X
  obtain ⟨Y1, y⟩ := Y
  cases h0
  cases h1
  refine ⟨x, rfl, ?_⟩
  have h2 := f.2
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf
  rw [hf] at h2
  exact Sigma.ext rfl (heq_of_eq h2.symm)

theorem edge_over {m n : ℕ} (g : FinPointed.of m ⟶ FinPointed.of n) (e : natTotal _⦋1⦌)
    (he : natProj.app _ e = finStarEdge g) :
    ∃ x : Fin m → ℕ, e.down.obj 0 = ⟨FinPointed.of m, x⟩ ∧
      e.down.obj 1 = ⟨FinPointed.of n, push g x⟩ := by
  have hL : e.down ⋙ CategoryOfElements.π natGamma = ComposableArrows.mk₁ g :=
    congrArg ULift.down he
  exact hom_over g (e.down.map' 0 1) (Functor.congr_obj hL 0) (Functor.congr_obj hL 1)
    (by
      have h := Functor.congr_hom hL (homOfLE (by decide : (0 : Fin 2) ≤ 1))
      simp only at h
      exact h)

theorem total_one (y : Fin 1 → ℕ) : total ⟨FinPointed.of 1, y⟩ = y 0 :=
  Fin.sum_univ_one y

theorem transport_vertex {A : SSet.{0}} {m n : ℕ} (g : FinPointed.of m ⟶ FinPointed.of n)
    {F₀ F₁ : A ⟶ natTotal} {H : A ⊗ Δ[1] ⟶ natTotal}
    (hH : CocartTransport natProj (finStarEdge g) F₀ F₁ H) (w : A _⦋0⦌) :
    ∃ x : Fin m → ℕ, F₀.app _ w = constSimplex ⟨FinPointed.of m, x⟩ (op ⦋0⦌) ∧
      F₁.app _ w = constSimplex ⟨FinPointed.of n, push g x⟩ (op ⦋0⦌) := by
  obtain ⟨x, h0, h1⟩ := edge_over g _ (homotopy_edge_proj H _ hH.2.2.1 w)
  exact ⟨x, (homotopy_vertex H F₀ 0 hH.1 w).trans (by rw [h0]),
    (homotopy_vertex H F₁ 1 hH.2.1 w).trans (by rw [h1])⟩

theorem under_tensor_vertex {P : underlyingCategory natProj ⊗ underlyingCategory natProj ⟶
    natTotal} {F : underlyingCategory natProj ⊗ underlyingCategory natProj ⟶
    underlyingCategory natProj}
    (h1 : ∃ H, CocartTransport natProj (finStarEdge (FinPointed.proj 2 0)) P (fst _ _ ≫ natι) H)
    (h2 : ∃ H, CocartTransport natProj (finStarEdge (FinPointed.proj 2 1)) P (snd _ _ ≫ natι) H)
    (h3 : ∃ H, CocartTransport natProj
      (finStarEdge (FinPointed.ofPartial (m := 2) (n := 1) fun _ => some 0)) P (F ≫ natι) H)
    (w : (underlyingCategory natProj ⊗ underlyingCategory natProj) _⦋0⦌) :
    (F ≫ under).app _ w = (underPair ≫ addMap).app _ w := by
  obtain ⟨H1, hH1⟩ := h1
  obtain ⟨H2, hH2⟩ := h2
  obtain ⟨H3, hH3⟩ := h3
  obtain ⟨x1, p1, e1⟩ := transport_vertex _ hH1 w
  obtain ⟨x2, p2, e2⟩ := transport_vertex _ hH2 w
  obtain ⟨x3, p3, e3⟩ := transport_vertex _ hH3 w
  have q1 : x1 = x3 := eq_of_heq (Sigma.mk.inj_iff.1
    (congrArg (fun s => s.down.obj 0) (p1.symm.trans p3))).2
  have q2 : x2 = x3 := eq_of_heq (Sigma.mk.inj_iff.1
    (congrArg (fun s => s.down.obj 0) (p2.symm.trans p3))).2
  have t1 : total (((fst _ _ ≫ natι).app _ w).down.obj 0) =
      push (FinPointed.proj 2 0) x1 0 := by
    rw [e1]; exact total_one _
  have t2 : total (((snd _ _ ≫ natι).app _ w).down.obj 0) =
      push (FinPointed.proj 2 1) x2 0 := by
    rw [e2]; exact total_one _
  have t3 : total (((F ≫ natι).app _ w).down.obj 0) =
      push (FinPointed.ofPartial (m := 2) (n := 1) fun _ => some 0) x3 0 := by
    rw [e3]; exact total_one _
  change total (((F ≫ natι).app _ w).down.obj 0) =
    total (((fst _ _ ≫ natι).app _ w).down.obj 0) +
      total (((snd _ _ ≫ natι).app _ w).down.obj 0)
  rw [t1, t2, t3, q1, q2]
  simp only [push, FinPointed.ofPartial, Fin.isValue, InducedCategory.homMk_hom, Option.bind_some,
      ↓reduceIte, Fin.sum_univ_two, FinPointed.proj, ite_eq_left_iff, reduceCtorEq, imp_false,
      Decidable.not_not, Finset.sum_ite_eq', Finset.mem_univ]

theorem natConst_hom_ext {Z : SSet.{0}} {M M' : Z ⟶ natConst}
    (h : ∀ w : Z _⦋0⦌, M.app _ w = M'.app _ w) : M = M' := by
  ext k x
  have hM := NatTrans.naturality_apply M (SimplexCategory.const ⦋0⦌ k.unop 0).op x
  have hM' := NatTrans.naturality_apply M' (SimplexCategory.const ⦋0⦌ k.unop 0).op x
  exact hM.symm.trans ((h _).trans hM')

theorem eq_natTensor {P : underlyingCategory natProj ⊗ underlyingCategory natProj ⟶ natTotal}
    {F : underlyingCategory natProj ⊗ underlyingCategory natProj ⟶ underlyingCategory natProj}
    (h1 : ∃ H, CocartTransport natProj (finStarEdge (FinPointed.proj 2 0)) P (fst _ _ ≫ natι) H)
    (h2 : ∃ H, CocartTransport natProj (finStarEdge (FinPointed.proj 2 1)) P (snd _ _ ≫ natι) H)
    (h3 : ∃ H, CocartTransport natProj
      (finStarEdge (FinPointed.ofPartial (m := 2) (n := 1) fun _ => some 0)) P (F ≫ natι) H) :
    F = natTensor := by
  have hF : F ≫ under = natTensor ≫ under := natConst_hom_ext fun w =>
    (under_tensor_vertex h1 h2 h3 w).trans
      (under_tensor_vertex transport_fst transport_snd transport_tensor w).symm
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  change F ≫ natι = natTensor ≫ natι
  rw [natι_eq, ← Category.assoc, hF, Category.assoc]

end NatGammaTensor
