/-
Simplices of singular manifolds ending in a decomposition.
-/
import Canon.Lemmas.InfinityCat.CoherentFactor
import Canon.Lemmas.InfinityCat.RightFibrationStar
import Canon.Topology.Stratified.Conical.BasicsNerve

/-!
# Simplices from basics to a decomposition

Let singular manifolds `X i` be embedded in `Y` so that every family of embeddings of a basic
in `Y` factors through exactly one of them, the diagram of these embeddings being `Φ`.  A
simplex of singular manifolds with a side `0` of basics and a side `1` in `Φ` then has, on each
pair of vertices of the two sides, an index.  When this index is everywhere `i` the simplex
pulls back along the embeddings to one with `X i` at the chosen vertices of the side `1`.

## Main definitions and results

* `BManifold.IsDecomposition Φ`: families of embeddings of basics factor through one summand.
* `BManifold.LandsAt`, `BManifold.StarSimplex`, `BManifold.StarSimplex.data`.
-/

open CategoryTheory Opposite Simplicial SimplicialCategory Topology InfinityCat CoherentNerve

noncomputable section

namespace BManifold

open SetBelowChain

/-- Simplices of morphisms are determined by their composite with an embedding. -/
theorem sComp_constSimplex_injective {A A' A'' : SnglrInfty} (g : A' ⟶ A'')
    (d : SimplexCategoryᵒᵖ) :
    Function.Injective fun w : (sHom A A').obj d => sComp w (constSimplex g d) := by
  intro w w' h
  refine Subtype.ext (funext fun z => ?_)
  have hval := congrFun (congrArg Subtype.val h) z
  exact congrArg Prod.snd ((constSimplex g d).2.1.injective
    (a₁ := (z.1, w.1 z)) (a₂ := (z.1, w'.1 z)) (Prod.ext rfl hval))

variable {S : Type 1} (Φ : SetBelowChain S 0 ⥤ SnglrInfty)

/-- The cone has the tip as largest element. -/
theorem le_tip : ∀ q : SetBelowChain S 0, q ≤ level 0
  | Sum.inl _ => trivial
  | Sum.inr ⟨j⟩ => (Subsingleton.elim (α := Fin 1) j 0).le

/-- The embedding in the tip. -/
def toTip (q : SetBelowChain S 0) : Φ.obj q ⟶ Φ.obj (level 0) :=
  Φ.map (homOfLE (le_tip q))

theorem map_toTip {p q : SetBelowChain S 0} (h : p ≤ q) :
    Φ.map (homOfLE h) ≫ toTip Φ q = toTip Φ p :=
  (Φ.map_comp _ _).symm

/-- Every family of embeddings of a basic in the tip factors through a member of the set below
it, and through one only. -/
structure IsDecomposition : Prop where
  exists_factor : ∀ A : SnglrInfty, A.space.IsBasic → ∀ (d : SimplexCategoryᵒᵖ)
    (f : (sHom A (Φ.obj (level 0))).obj d), ∃ (i : S) (w : (sHom A (Φ.obj (src i))).obj d),
      sComp w (constSimplex (toTip Φ (src i)) d) = f
  index_eq : ∀ A : SnglrInfty, A.space.IsBasic → ∀ (d : SimplexCategoryᵒᵖ) (i j : S)
    (w : (sHom A (Φ.obj (src i))).obj d) (w' : (sHom A (Φ.obj (src j))).obj d),
      sComp w (constSimplex (toTip Φ (src i)) d) = sComp w' (constSimplex (toTip Φ (src j)) d) →
        i = j

variable {Φ} {J : Type} [LinearOrder J]
  {σ : EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrInfty}
  {p : J →o SetBelowChain S 0} {a b c : J} {i j : S}

/-- The composite with the embedding in the tip of the value at a chain of paths. -/
def toTipSimplex (hb : σ.obj ⟨b⟩ = Φ.obj (p b)) (d : SimplexCategoryᵒᵖ)
    (v : (Chains a b).obj d) : (sHom (σ.obj ⟨a⟩) (Φ.obj (level 0))).obj d :=
  sComp ((σ.map ⟨a⟩ ⟨b⟩).app d v) (constSimplex (eqToHom hb ≫ toTip Φ (p b)) d)

theorem map_toTipSimplex (hb : σ.obj ⟨b⟩ = Φ.obj (p b)) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (v : (Chains a b).obj d) :
    (sHom _ _).map θ (toTipSimplex hb d v) = toTipSimplex hb d' ((Chains a b).map θ v) := by
  unfold toTipSimplex
  rw [sComp_map, map_constSimplex]
  exact congrArg (fun w => sComp w (constSimplex (eqToHom hb ≫ toTip Φ (p b)) d'))
    (NatTrans.naturality_apply (σ.map ⟨a⟩ ⟨b⟩) θ v).symm

/-- A simplex factors through the summand `i`. -/
def Factors {A : SnglrInfty} {d : SimplexCategoryᵒᵖ} (i : S)
    (f : (sHom A (Φ.obj (level 0))).obj d) : Prop :=
  ∃ w : (sHom A (Φ.obj (src i))).obj d, sComp w (constSimplex (toTip Φ (src i)) d) = f

theorem Factors.map {A : SnglrInfty} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    {f : (sHom A (Φ.obj (level 0))).obj d} (h : Factors i f) :
    Factors i ((sHom _ _).map θ f) := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨(sHom _ _).map θ w, by rw [sComp_map, map_constSimplex]⟩

variable (Φ σ p a b i) in
/-- All values between `a` and `b` land in the summand `i`. -/
def LandsAt : Prop :=
  ∃ hb : σ.obj ⟨b⟩ = Φ.obj (p b),
    ∀ (d : SimplexCategoryᵒᵖ) (v : (Chains a b).obj d), Factors i (toTipSimplex hb d v)

/-- The chain at the path from `a` to `b` without intermediate vertices. -/
def edgeChain (hab : a ≤ b) : (Chains a b).obj (op ⦋0⦌) :=
  homEquiv' _ _ (edgePath a b hab)

/-- The index of a pair of vertices is the one of any of its values, and there is one. -/
theorem exists_index (hΦ : IsDecomposition Φ) (ha : (σ.obj ⟨a⟩).space.IsBasic)
    (hb : σ.obj ⟨b⟩ = Φ.obj (p b)) (hab : a ≤ b) :
    ∃ i, LandsAt Φ σ p a b i ∧ ∀ j (d : SimplexCategoryᵒᵖ) (v : (Chains a b).obj d),
      Factors j (toTipSimplex hb d v) → j = i := by
  obtain ⟨i, w₀, hw₀⟩ := hΦ.exists_factor _ ha _ (toTipSimplex hb _ (edgeChain hab))
  have edge : ∀ j, Factors j (toTipSimplex hb _ (edgeChain hab)) → j = i := by
    rintro j ⟨w, hw⟩
    exact hΦ.index_eq _ ha _ j i w w₀ (hw.trans hw₀.symm)
  have key : ∀ j (d : SimplexCategoryᵒᵖ) (v : (Chains a b).obj d),
      Factors j (toTipSimplex hb d v) → j = i := by
    intro j d v hv
    have h₀ := hv.map (SimplexCategory.const ⦋0⦌ d.unop 0).op
    rw [map_toTipSimplex] at h₀
    obtain ⟨P, hP⟩ := (homEquiv' (SimplicialThickening.mk a) (SimplicialThickening.mk b)).surjective
      ((Chains a b).map (SimplexCategory.const ⦋0⦌ d.unop 0).op v)
    rw [← hP] at h₀
    have hom : edgePath a b hab ⟶ P := ⟨⟨⟨fun k hk => hk.elim (fun e => e ▸ P.left)
      fun e => e ▸ P.right⟩⟩⟩
    let E : (Chains a b).obj (op ⦋1⦌) := ComposableArrows.mk₁ hom
    obtain ⟨k, hk⟩ := hΦ.exists_factor _ ha _ (toTipSimplex hb _ E)
    have e₁ : (Chains a b).map (SimplexCategory.δ (1 : Fin 2)).op E = edgeChain hab :=
      ComposableArrows.ext₀ rfl
    have e₀ : (Chains a b).map (SimplexCategory.δ (0 : Fin 2)).op E = homEquiv' _ _ P :=
      ComposableArrows.ext₀ rfl
    have f₁ := Factors.map (SimplexCategory.δ (1 : Fin 2)).op (f := toTipSimplex hb _ E) hk
    have f₀ := Factors.map (SimplexCategory.δ (0 : Fin 2)).op (f := toTipSimplex hb _ E) hk
    rw [map_toTipSimplex, e₁] at f₁
    rw [map_toTipSimplex, e₀] at f₀
    obtain ⟨w, hw⟩ := h₀
    obtain ⟨w', hw'⟩ := f₀
    exact (hΦ.index_eq _ ha _ j k w w' (hw.trans hw'.symm)).trans (edge k f₁)
  refine ⟨i, ⟨hb, fun d v => ?_⟩, key⟩
  obtain ⟨j, hj⟩ := hΦ.exists_factor _ ha _ (toTipSimplex hb d v)
  obtain rfl := key j d v hj
  exact hj

/-- One value landing in a summand makes all land in it. -/
theorem landsAt_of_factors (hΦ : IsDecomposition Φ) (ha : (σ.obj ⟨a⟩).space.IsBasic)
    (hb : σ.obj ⟨b⟩ = Φ.obj (p b)) (hab : a ≤ b) {d : SimplexCategoryᵒᵖ}
    (v : (Chains a b).obj d) (h : Factors i (toTipSimplex hb d v)) : LandsAt Φ σ p a b i := by
  obtain ⟨i', h', huniq⟩ := exists_index hΦ ha hb hab
  rwa [huniq i d v h]

/-- The index of a pair of vertices is unique. -/
theorem LandsAt.unique (hΦ : IsDecomposition Φ) (ha : (σ.obj ⟨a⟩).space.IsBasic) (hab : a ≤ b)
    (h : LandsAt Φ σ p a b i) (h' : LandsAt Φ σ p a b j) : i = j := by
  obtain ⟨hb, hi⟩ := h
  obtain ⟨i', -, huniq⟩ := exists_index hΦ ha hb hab
  exact (huniq i _ _ (hi _ (edgeChain hab))).trans
    (huniq j _ _ (h'.2 _ (edgeChain hab))).symm

/-- The index passes from a vertex of the side of basics to an earlier one. -/
theorem LandsAt.of_source (hΦ : IsDecomposition Φ) (ha : (σ.obj ⟨a⟩).space.IsBasic) (hac : a ≤ c)
    (hcb : c ≤ b) (h : LandsAt Φ σ p c b i) : LandsAt Φ σ p a b i := by
  obtain ⟨hb, hi⟩ := h
  refine landsAt_of_factors hΦ ha hb (hac.trans hcb)
    (Chains.comp (edgeChain hac) (edgeChain hcb)) ?_
  obtain ⟨w, hw⟩ := hi _ (edgeChain hcb)
  refine ⟨sComp ((σ.map ⟨a⟩ ⟨c⟩).app _ (edgeChain hac)) w, ?_⟩
  rw [sComp_assoc, hw]
  unfold toTipSimplex
  rw [map_app_comp, sComp_assoc]

/-- The index passes along the side in the diagram. -/
theorem LandsAt.of_target (hΦ : IsDecomposition Φ) (ha : (σ.obj ⟨a⟩).space.IsBasic) (hac : a ≤ c)
    (hcb : c ≤ b) (hb : σ.obj ⟨b⟩ = Φ.obj (p b))
    (hside : ∀ (hc : σ.obj ⟨c⟩ = Φ.obj (p c)) (d : SimplexCategoryᵒᵖ) (v : (Chains c b).obj d),
      toTipSimplex hb d v = constSimplex (eqToHom hc ≫ toTip Φ (p c)) d)
    (h : LandsAt Φ σ p a c i) : LandsAt Φ σ p a b i := by
  obtain ⟨hc, hi⟩ := h
  refine landsAt_of_factors hΦ ha hb (hac.trans hcb)
    (Chains.comp (edgeChain hac) (edgeChain hcb)) ?_
  obtain ⟨w, hw⟩ := hi _ (edgeChain hac)
  refine ⟨w, hw.trans ?_⟩
  unfold toTipSimplex
  rw [map_app_comp, sComp_assoc]
  exact congrArg (sComp _) (hside hc _ (edgeChain hcb)).symm

/-- Landing can be tested after a restriction. -/
theorem landsAt_comap {K : Type} [LinearOrder K] (f : K →o J) {a b : K}
    (hΦ : IsDecomposition Φ) (ha : (σ.obj ⟨f a⟩).space.IsBasic) (hab : a ≤ b) :
    LandsAt Φ ((SimplicialThickening.functor f).comp SSet σ) (p.comp f) a b i ↔
      LandsAt Φ σ p (f a) (f b) i := by
  refine ⟨fun ⟨hb, h⟩ => ?_, fun ⟨hb, h⟩ => ⟨hb, fun d v => h d (Chains.push f v)⟩⟩
  exact landsAt_of_factors hΦ ha hb (f.monotone hab) (Chains.push f (edgeChain hab))
    (h _ (edgeChain hab))

variable (Φ σ p) in
/-- A simplex with a side `0` of basics and a side `1` in the diagram, all of which lands in
the summand `i`. -/
structure StarSimplex (t : J →o Fin 2) (i : S) : Prop where
  obj_eq : ∀ a, t a = 1 → σ.obj ⟨a⟩ = Φ.obj (p a)
  side : ∀ (a b : J) (ha : t a = 1) (hb : t b = 1) (hab : a ≤ b) (d : SimplexCategoryᵒᵖ)
    (v : (Chains a b).obj d), (σ.map ⟨a⟩ ⟨b⟩).app d v = constSimplex
      (eqToHom (obj_eq a ha) ≫ Φ.map (homOfLE (p.monotone hab)) ≫ eqToHom (obj_eq b hb).symm) d
  lands : ∀ (a b : J), a ≤ b → t a = 0 → t b = 1 → LandsAt Φ σ p a b i
  below : ∀ a, t a = 1 → src i ≤ p a

namespace StarSimplex

variable {t : J →o Fin 2}

/-- The restriction along a monotone map. -/
theorem comap (h : StarSimplex Φ σ p t i) {K : Type} [LinearOrder K] (f : K →o J) :
    StarSimplex Φ ((SimplicialThickening.functor f).comp SSet σ) (p.comp f) (t.comp f) i where
  obj_eq a ha := h.obj_eq (f a) ha
  side a b ha hb hab d v := h.side (f a) (f b) ha hb (f.monotone hab) d (Chains.push f v)
  lands a b hab ha hb :=
    ⟨h.obj_eq (f b) hb, fun d v => (h.lands (f a) (f b) (f.monotone hab) ha hb).2 d
      (Chains.push f v)⟩
  below a ha := h.below (f a) ha

/-- The new object at a vertex, over the old one: the summand on the side `1` before the time
`1`, the old one elsewhere. -/
def pick (h : StarSimplex Φ σ p t i) (τ : J →o Fin 2) (a : J) : Over (σ.obj ⟨a⟩) :=
  if ha : t a = 1 ∧ τ a = 0 then
    Over.mk (Φ.map (homOfLE (h.below a ha.1)) ≫ eqToHom (h.obj_eq a ha.1).symm)
  else Over.mk (𝟙 _)

/-- The pullback of the simplex along the embeddings of the summand. -/
def data (h : StarSimplex Φ σ p t i) (τ : J →o Fin 2) : FactorData σ where
  obj a := (h.pick τ a).left
  hom a := (h.pick τ a).hom
  injective _ _ d := sComp_constSimplex_injective _ d
  exists_factor a b d v := by
    have hab : a ≤ b := SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0)
    suffices ∀ Pa Pb, Pa = h.pick τ a → Pb = h.pick τ b →
        ∃ w : (sHom Pa.left Pb.left).obj d, sComp w (constSimplex Pb.hom d) =
          sComp (constSimplex Pa.hom d) ((σ.map ⟨a⟩ ⟨b⟩).app d v) from this _ _ rfl rfl
    intro Pa Pb hPa hPb
    by_cases hb : t b = 1 ∧ τ b = 0
    swap
    · rw [pick, dif_neg hb] at hPb
      subst hPb
      refine ⟨sComp (constSimplex Pa.hom d) ((σ.map ⟨a⟩ ⟨b⟩).app d v), ?_⟩
      change sComp _ (constSimplex (𝟙 _) d) = _
      rw [constSimplex_id, sComp_id]
    rw [pick, dif_pos hb] at hPb
    subst hPb
    have hτa : τ a = 0 := le_antisymm ((τ.monotone hab).trans hb.2.le) (Fin.zero_le _)
    by_cases hta : t a = 1
    · rw [pick, dif_pos ⟨hta, hτa⟩] at hPa
      subst hPa
      refine ⟨sId _ d, ?_⟩
      rw [sId_comp, h.side a b hta hb.1 hab d v, sComp_constSimplex]
      refine congrArg (constSimplex · d) ?_
      change _ = (_ ≫ _) ≫ _
      rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Category.assoc,
        ← Φ.map_comp]
      rfl
    · rw [pick, dif_neg fun hh => hta hh.1] at hPa
      subst hPa
      have hta' : t a = 0 := (Fin.exists_fin_two.1 ⟨t a, rfl⟩).resolve_right hta
      obtain ⟨hb', hfac⟩ := h.lands a b hab hta' hb.1
      obtain ⟨w, hw⟩ := hfac d v
      refine ⟨w, ?_⟩
      change _ = sComp (constSimplex (𝟙 _) d) _
      rw [constSimplex_id, sId_comp]
      refine sComp_constSimplex_injective (eqToHom hb' ≫ toTip Φ (p b)) d ?_
      dsimp only
      refine Eq.trans ?_ hw
      rw [sComp_assoc, sComp_constSimplex]
      refine congrArg (fun g => sComp w (constSimplex g d)) ?_
      change (_ ≫ _) ≫ _ ≫ _ = _
      rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, map_toTip]

/-- Away from the summand the pullback changes nothing. -/
theorem data_functor_eq_self (h : StarSimplex Φ σ p t i) (τ : J →o Fin 2)
    (hn : ∀ a, ¬(t a = 1 ∧ τ a = 0)) : (h.data τ).functor = σ := by
  have e : ∀ a, h.pick τ a = Over.mk (𝟙 _) := fun a => dif_neg (hn a)
  refine ((h.data τ).eq_functor σ (fun a => (congrArg Comma.left (e a)).symm)
    fun a b d v => ?_).symm
  have key : ∀ (c : J) (P : Over (σ.obj ⟨c⟩)) (hP : P = Over.mk (𝟙 _))
      (e' : σ.obj ⟨c⟩ = P.left), eqToHom e' ≫ P.hom = 𝟙 _ := by
    rintro c _ rfl e'
    rw [eqToHom_refl, Category.id_comp]
    rfl
  change sComp _ (constSimplex (eqToHom _ ≫ (h.pick τ b).hom) d) =
    sComp (constSimplex (eqToHom _ ≫ (h.pick τ a).hom) d) _
  rw [key b _ (e b), key a _ (e a), constSimplex_id, constSimplex_id, sId_comp, sComp_id]

/-- On the side `1` the pullback is the diagram at the moved vertices. -/
theorem data_functor_eq_diagram (h : StarSimplex Φ σ p t i) (τ : J →o Fin 2)
    (ht : ∀ a, t a = 1) (p' : J →o SetBelowChain S 0)
    (hp' : ∀ a, p' a = if τ a = 0 then src i else p a) :
    (h.data τ).functor = ofOrderFunctor (p'.monotone.functor ⋙ Φ) := by
  have hle : ∀ a, p' a ≤ p a := fun a => by
    rw [hp']
    split_ifs
    · exact h.below a (ht a)
    · exact le_refl _
  have hpick : ∀ a, ∃ e : Φ.obj (p' a) = (h.pick τ a).left,
      eqToHom e ≫ (h.pick τ a).hom =
        Φ.map (homOfLE (hle a)) ≫ eqToHom (h.obj_eq a (ht a)).symm := by
    intro a
    by_cases hτ : τ a = 0
    · have e₁ : p' a = src i := (hp' a).trans (if_pos hτ)
      rw [pick, dif_pos ⟨ht a, hτ⟩]
      refine ⟨congrArg Φ.obj e₁, ?_⟩
      change _ ≫ _ ≫ _ = _
      rw [← eqToHom_map Φ e₁, ← Category.assoc, ← Φ.map_comp]
      rfl
    · have e₁ : p' a = p a := (hp' a).trans (if_neg hτ)
      rw [pick, dif_neg fun hh => hτ hh.2]
      refine ⟨(congrArg Φ.obj e₁).trans (h.obj_eq a (ht a)).symm, ?_⟩
      change _ ≫ 𝟙 _ = _
      rw [Category.comp_id, ← eqToHom_trans (congrArg Φ.obj e₁),
        ← eqToHom_map Φ e₁]
      rfl
  refine ((h.data τ).eq_functor (ofOrderFunctor (p'.monotone.functor ⋙ Φ))
    (fun a => (hpick a).choose) fun a b d v => ?_).symm
  have hab : a ≤ b := SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0)
  change sComp (constSimplex (Φ.map (homOfLE (p'.monotone hab))) d)
      (constSimplex (eqToHom (hpick b).choose ≫ (h.pick τ b).hom) d) =
    sComp (constSimplex (eqToHom (hpick a).choose ≫ (h.pick τ a).hom) d) _
  rw [(hpick b).choose_spec, (hpick a).choose_spec, h.side a b (ht a) (ht b) hab d v,
    sComp_constSimplex, sComp_constSimplex]
  refine congrArg (constSimplex · d) ?_
  rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Category.assoc,
    ← Category.assoc, ← Φ.map_comp, ← Φ.map_comp]
  rfl

end StarSimplex

end BManifold
