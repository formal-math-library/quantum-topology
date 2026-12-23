import Canon.TensorCat.DualCoend
import Canon.Lemmas.CoendAlgebra.CrossedCoend
import Canon.Lemmas.TensorCat.BraidingTranspose

/-!
# The coend `∫ X ⊗ X∨` of the crossed sets of a group

The crossed sets of a group `G`, with the invariant relations between them, form a braided
monoidal category with duals in which the braiding is not symmetric. Its coend `∫ X ⊗ X∨` is
the crossed set of the pairs `(s, c)` of elements of `G`: the morphism `i_V` relates a point
`v` of `V` and a point `d` of `V∨` to the pairs `(s, c)` with `s` the degree of `d` in `V` and
`v = c • d`.

The product of the coend relates `(s₁, c₁)` and `(s₂, c₂)` to `(s₂ s₁, c₁)` when
`c₂ = s₁ c₁ s₁⁻¹`, and to nothing otherwise.
-/

namespace CategoryTheory.CrossedRel

open MonoidalCategory

variable {G : Type} [Group G]

/-- The evaluation `X ⊗ X∨ ⟶ 𝟙` of a crossed set relates the pairs of equal points. -/
@[simp] theorem rel_leftEvaluation (X : CrossedRel G) (p : (X ⊗ (ᘁX : CrossedRel G)).α)
    (u : (𝟙_ (CrossedRel G)).α) :
    Hom.rel (ε_ (ᘁX : CrossedRel G) X) p u ↔
      @_root_.Prod.fst X.α X.α p = @_root_.Prod.snd X.α X.α p := Iff.rfl

/-- The coevaluation `𝟙 ⟶ X∨ ⊗ X` of a crossed set relates the pairs of equal points. -/
@[simp] theorem rel_leftCoevaluation (X : CrossedRel G) (u : (𝟙_ (CrossedRel G)).α)
    (p : ((ᘁX : CrossedRel G) ⊗ X).α) :
    Hom.rel (η_ (ᘁX : CrossedRel G) X) u p ↔
      @_root_.Prod.fst X.α X.α p = @_root_.Prod.snd X.α X.α p := Iff.rfl

/-- The transpose of a morphism of crossed sets is the opposite relation. -/
theorem rel_leftAdjointMate {V W : CrossedRel G} (f : V ⟶ W) (w : W.α) (v : V.α) :
    Hom.rel (ᘁf) (w : (ᘁW : CrossedRel G).α) (v : (ᘁV : CrossedRel G).α) ↔ Hom.rel f v w := by
  simp only [leftAdjointMate, rel_whiskerLeft, rel_whiskerRight, rel_comp, rel_associator_hom,
    rel_leftUnitor_inv, rel_rightUnitor_hom, exists_tensor, exists_eq_left', rel_leftEvaluation,
    rel_leftCoevaluation]
  constructor
  · rintro ⟨x, y, y₁, ⟨rfl, rfl⟩, x₁, y₂, y₃, ⟨⟨rfl, h⟩, rfl⟩, x₂, _, ⟨rfl, rfl⟩, rfl⟩
    exact h
  · intro h
    exact ⟨v, v, w, ⟨rfl, rfl⟩, v, w, w, ⟨⟨rfl, h⟩, rfl⟩, v, PUnit.unit, ⟨rfl, rfl⟩, rfl⟩

variable (G) in
/-- The coend `∫ X ⊗ X∨` of crossed sets: the pairs `(s, c)` of elements of the group, under
conjugation, with the degree `c s c⁻¹ s⁻¹`. -/
abbrev leftCoend : CrossedRel G where
  α := CoendPt G
  deg p := p.move * p.base * p.move⁻¹ * p.base⁻¹
  deg_smul g p := by
    simp only [CoendPt.smul_base, CoendPt.smul_move]
    group

/-- The coend map `i_V` of a crossed set `V`: a point `v` of `V` and a point `d` of `V∨` are
related to `(s, c)` when `d` has degree `s` in `V` and `v = c • d`. -/
def leftCoendι (V : CrossedRel G) : V ⊗ (ᘁV : CrossedRel G) ⟶ leftCoend G :=
  (⟨fun p q => q.base = V.deg p.2 ∧ p.1 = q.move • (p.2 : V.α),
    fun {p q} ⟨hb, hm⟩ => by
      change V.deg p.1 * (V.deg p.2)⁻¹ = q.move * q.base * q.move⁻¹ * q.base⁻¹
      rw [hm, V.deg_smul, hb],
    fun g p q ⟨hb, hm⟩ => ⟨by
      change g * q.base * g⁻¹ = V.deg (g • p.2)
      rw [V.deg_smul, hb], by
      change g • p.1 = (g * q.move * g⁻¹) • g • p.2
      rw [hm, smul_smul, smul_smul, inv_mul_cancel_right]⟩⟩ :
    Hom (V ⊗ (ᘁV : CrossedRel G)) (leftCoend G))

/-- The coend map `i_V` of a crossed set on points. -/
theorem rel_leftCoendι (V : CrossedRel G) (v d : V.α) (q : CoendPt G) :
    Hom.rel (leftCoendι V) ((v, d) : V.α × V.α) q ↔ q.base = V.deg d ∧ v = q.move • d :=
  Iff.rfl

open TensorCat in
/-- The coend maps of crossed sets are dinatural. -/
theorem isDinaturalDual_leftCoendι :
    IsDinaturalDual (𝟭 (CrossedRel G)) fun V => leftCoendι V := by
  intro A B f
  refine hom_ext fun p q => ?_
  obtain ⟨a, b'⟩ := p
  simp only [Functor.id_map, Functor.id_obj, rel_comp, rel_whiskerLeft, rel_whiskerRight,
    exists_tensor, rel_leftAdjointMate]
  constructor
  · rintro ⟨b, _, ⟨h, rfl⟩, hb, hm⟩
    obtain rfl : b = q.move • b' := hm
    have h' : Hom.rel f (q.move⁻¹ • a) b' := by
      rw [rel_smul_left, inv_inv]
      exact h
    exact ⟨a, q.move⁻¹ • a, ⟨rfl, h'⟩, hb.trans (deg_eq f h').symm, (smul_inv_smul _ _).symm⟩
  · rintro ⟨_, a', ⟨rfl, h⟩, hb, hm⟩
    obtain rfl : a = q.move • a' := hm
    exact ⟨q.move • b', b', ⟨smul_rel f _ h, rfl⟩, hb.trans (deg_eq f h), rfl⟩

section Universal

variable {M : CrossedRel G} (g : ∀ V : CrossedRel G, V ⊗ (ᘁV : CrossedRel G) ⟶ M)
  (hg : TensorCat.IsDinaturalDual (𝟭 (CrossedRel G)) g)

include hg

/-- A dinatural family on crossed sets is determined on a crossed set `V` by its value on the
free crossed set on a point of `V`. -/
theorem dinaturalDual_toOrbit (V : CrossedRel G) (v d : V.α) (m : M.α) :
    Hom.rel (g V) ((v, d) : V.α × V.α) m ↔
      ∃ a : G, a • d = v ∧ Hom.rel (g (orbit (V.deg d))) ((a, 1) : G × G) m := by
  have h := congrArg (fun f => Hom.rel f ((v, 1) : V.α × G) m) (hg (toOrbit V d))
  simp only [Functor.id_map, Functor.id_obj, rel_comp, rel_whiskerLeft, rel_whiskerRight,
    exists_tensor, rel_leftAdjointMate, rel_toOrbit, eq_iff_iff] at h
  constructor
  · intro h₁
    obtain ⟨a, _, ⟨ha, rfl⟩, h₂⟩ := h.2 ⟨v, d, ⟨rfl, one_smul _ _⟩, h₁⟩
    exact ⟨a, ha, h₂⟩
  · rintro ⟨a, ha, h₂⟩
    obtain ⟨_, _, ⟨rfl, rfl⟩, h₁⟩ := h.1 ⟨a, 1, ⟨ha, rfl⟩, h₂⟩
    rwa [one_smul] at h₁

/-- A dinatural family on crossed sets, on the free crossed sets on points of conjugate
degrees. -/
theorem dinaturalDual_orbitMul (s u a b : G) (m : M.α) :
    Hom.rel (g (orbit s)) ((a * u, b) : G × G) m ↔
      Hom.rel (g (orbit (u * s * u⁻¹))) ((a, b * u⁻¹) : G × G) m := by
  have h := congrArg (fun f => Hom.rel f ((a, b) : G × G) m) (hg (orbitMul s u))
  simp only [Functor.id_map, Functor.id_obj, rel_comp, rel_whiskerLeft, rel_whiskerRight,
    exists_tensor, rel_leftAdjointMate, rel_orbitMul, eq_iff_iff] at h
  constructor
  · intro h₁
    obtain ⟨_, a', ⟨rfl, rfl⟩, h₂⟩ := h.1 ⟨a * u, b, ⟨rfl, rfl⟩, h₁⟩
    rwa [mul_inv_cancel_right]
  · intro h₁
    obtain ⟨_, _, ⟨rfl, rfl⟩, h₂⟩ := h.2 ⟨a, b * u⁻¹, ⟨rfl, inv_mul_cancel_right b u⟩, h₁⟩
    exact h₂

/-- The morphism out of the coend of crossed sets that a dinatural family induces: the pair
`(s, c)` goes where the family on the free crossed set on a point of degree `s` sends the pair
of `c` and `1`. -/
def leftCoendDesc : leftCoend G ⟶ M :=
  (⟨fun p m => Hom.rel (g (orbit p.base)) ((p.move, 1) : G × G) m,
    fun {p m} h => by
      rw [← deg_eq _ h]
      change p.move * p.base * p.move⁻¹ * p.base⁻¹ =
        p.move * p.base * p.move⁻¹ * (1 * p.base * 1⁻¹)⁻¹
      group,
    fun u p m h => by
      change Hom.rel (g (orbit (u * p.base * u⁻¹))) ((u * p.move * u⁻¹, 1) : G × G) (u • m)
      have h₁ : Hom.rel (g (orbit p.base)) ((u * p.move, u * 1) : G × G) (u • m) :=
        smul_rel _ u h
      rw [mul_one] at h₁
      have h₂ := (dinaturalDual_orbitMul g hg p.base u (u * p.move * u⁻¹) u (u • m)).1
        (by rwa [inv_mul_cancel_right])
      rwa [mul_inv_cancel] at h₂⟩ : Hom (leftCoend G) M)

/-- A dinatural family on crossed sets factors through the coend maps. -/
theorem leftCoendι_leftCoendDesc (V : CrossedRel G) :
    leftCoendι V ≫ leftCoendDesc g hg = g V := by
  refine hom_ext fun p m => ?_
  obtain ⟨v, d⟩ := p
  rw [dinaturalDual_toOrbit g hg V v d m]
  constructor
  · rintro ⟨⟨s, c⟩, ⟨hb, hm⟩, h⟩
    obtain rfl : s = V.deg d := hb
    exact ⟨c, hm.symm, h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨⟨V.deg d, a⟩, ⟨rfl, ha.symm⟩, h⟩

omit hg in
/-- The coend map of the free crossed set on a point of degree `s` relates the pair of `c` and
`1` to `(s, c)` only. -/
theorem rel_leftCoendι_orbit (s c : G) (q : CoendPt G) :
    Hom.rel (leftCoendι (orbit s)) ((c, 1) : G × G) q ↔ q = ⟨s, c⟩ := by
  constructor
  · rintro ⟨hb, hm⟩
    refine CoendPt.ext ?_ ?_
    · rw [hb]
      change 1 * s * 1⁻¹ = s
      group
    · change c = q.move * 1 at hm
      rw [hm, mul_one]
  · rintro rfl
    exact ⟨by change s = 1 * s * 1⁻¹; group, (mul_one c).symm⟩

/-- A morphism out of the coend of crossed sets is determined by its composites with the coend
maps. -/
theorem leftCoendDesc_unique (h' : leftCoend G ⟶ M)
    (hh : ∀ V : CrossedRel G, leftCoendι V ≫ h' = g V) : h' = leftCoendDesc g hg := by
  refine hom_ext fun p m => ?_
  change Hom.rel h' p m ↔ Hom.rel (g (orbit p.base)) ((p.move, 1) : G × G) m
  rw [← hh (orbit p.base)]
  constructor
  · intro h
    exact ⟨p, (rel_leftCoendι_orbit p.base p.move p).2 rfl, h⟩
  · rintro ⟨q, h₁, h₂⟩
    rwa [(rel_leftCoendι_orbit p.base p.move q).1 h₁] at h₂

end Universal

open TensorCat in
/-- The crossed set of the pairs `(s, c)`, with the morphisms `i_V`, is the coend
`∫ X ⊗ X∨` of the crossed sets of `G`. -/
theorem isDualCoend_leftCoend :
    IsDualCoend (𝟭 (CrossedRel G)) (leftCoend G) fun V => leftCoendι V :=
  ⟨isDinaturalDual_leftCoendι, fun _ g hg => ⟨leftCoendDesc g hg,
    fun V => leftCoendι_leftCoendDesc g hg V, fun h' hh => leftCoendDesc_unique g hg h' hh⟩⟩

/-- A morphism out of the square of the coend of crossed sets, composed with the coend maps of
two free crossed sets, at the points `(c₁, 1)` and `(c₂, 1)`. -/
theorem rel_leftCoendι_tensorHom_comp {Z : CrossedRel G} (a : leftCoend G ⊗ leftCoend G ⟶ Z)
    (p₁ p₂ : CoendPt G) (z : Z.α) :
    Hom.rel ((leftCoendι (orbit p₁.base) ⊗ₘ leftCoendι (orbit p₂.base)) ≫ a)
        (((p₁.move, 1), (p₂.move, 1)) : (G × G) × (G × G)) z ↔
      Hom.rel a ((p₁, p₂) : CoendPt G × CoendPt G) z := by
  simp only [rel_comp, rel_tensorHom, exists_tensor]
  constructor
  · rintro ⟨q₁, q₂, ⟨h₁, h₂⟩, h⟩
    rwa [(rel_leftCoendι_orbit _ _ _).1 h₁, (rel_leftCoendι_orbit _ _ _).1 h₂] at h
  · intro h
    exact ⟨p₁, p₂, ⟨(rel_leftCoendι_orbit _ _ _).2 rfl, (rel_leftCoendι_orbit _ _ _).2 rfl⟩, h⟩

/-- The tensor products `i_L ⊗ i_M` of the coend maps of crossed sets are jointly
epimorphic. -/
theorem leftCoendι_tensorHom_jointly_epi ⦃Z : CrossedRel G⦄
    (a b : leftCoend G ⊗ leftCoend G ⟶ Z)
    (h : ∀ L M : CrossedRel G,
      (leftCoendι L ⊗ₘ leftCoendι M) ≫ a = (leftCoendι L ⊗ₘ leftCoendι M) ≫ b) : a = b := by
  refine hom_ext fun p z => ?_
  obtain ⟨p₁, p₂⟩ := p
  rw [← rel_leftCoendι_tensorHom_comp a, ← rel_leftCoendι_tensorHom_comp b, h]

/-- The isomorphism `M∨ ⊗ L∨ ≅ (L ⊗ M)∨` of crossed sets exchanges the two points. -/
theorem rel_leftDualTensorIso_inv (L M : CrossedRel G) (x' : M.α) (l' : L.α)
    (q : L.α × M.α) :
    Hom.rel (leftDualTensorIso L M).inv ((x', l') : M.α × L.α) q ↔ q = (l', x') := by
  let sw : (ᘁM : CrossedRel G) ⊗ (ᘁL : CrossedRel G) ⟶ (ᘁ(L ⊗ M) : CrossedRel G) :=
    (⟨fun p q => q = (p.2, p.1), fun {p q} h => by
        rw [h]
        change (M.deg p.1)⁻¹ * (L.deg p.2)⁻¹ = (L.deg p.2 * M.deg p.1)⁻¹
        rw [mul_inv_rev],
      fun g p q h => by
        rw [h]
        rfl⟩ : Hom ((ᘁM : CrossedRel G) ⊗ (ᘁL : CrossedRel G)) (ᘁ(L ⊗ M) : CrossedRel G))
  have e : (leftDualTensorIso L M).inv = sw := by
    apply TensorCat.hom_ext_whiskerLeft_comp_evaluation
    have e₁ : (L ⊗ M) ◁ (leftDualTensorIso L M).inv ≫ ε_ (ᘁ(L ⊗ M)) (L ⊗ M) =
        (α_ L M ((ᘁM) ⊗ (ᘁL))).hom ≫ L ◁ (α_ M (ᘁM) (ᘁL)).inv ≫
          L ◁ (ε_ (ᘁM) M ▷ (ᘁL)) ≫ L ◁ (λ_ (ᘁL)).hom ≫ ε_ (ᘁL) L := by
      rw [TensorCat.leftDualTensorIso_inv_comp_evaluation]
      monoidal
    rw [e₁]
    refine hom_ext fun p u => ?_
    obtain ⟨⟨l, x⟩, ⟨y, k⟩⟩ := p
    simp only [rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom,
      rel_associator_inv, rel_leftUnitor_hom, rel_leftEvaluation, exists_tensor, exists_eq_left']
    constructor
    · rintro ⟨_, _, _, _, ⟨rfl, h⟩, _, _, _, ⟨rfl, rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rfl⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨_, _, _, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨_, _, _, ⟨h, rfl⟩, h'⟩
      simp only at h h'
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨_, _, _, _, ⟨rfl, rfl⟩, _, PUnit.unit, _, ⟨rfl, rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rfl⟩
  rw [e]

/-- The product of the coend `∫ X ⊗ X∨` of crossed sets: `(s₁, c₁)` and `(s₂, c₂)` have a
product when `c₂ = s₁ c₁ s₁⁻¹`, and it is `(s₂ s₁, c₁)`. -/
def leftCoendMul : leftCoend G ⊗ leftCoend G ⟶ leftCoend G :=
  (⟨fun p q => p.2.move = p.1.base * p.1.move * p.1.base⁻¹ ∧
      q = ⟨p.2.base * p.1.base, p.1.move⟩,
    fun {p q} ⟨h₁, h₂⟩ => by
      change p.1.move * p.1.base * p.1.move⁻¹ * p.1.base⁻¹ *
        (p.2.move * p.2.base * p.2.move⁻¹ * p.2.base⁻¹) =
          q.move * q.base * q.move⁻¹ * q.base⁻¹
      rw [h₂, h₁]
      group,
    fun g p q ⟨h₁, h₂⟩ => by
      refine ⟨?_, ?_⟩
      · change g * p.2.move * g⁻¹ =
          g * p.1.base * g⁻¹ * (g * p.1.move * g⁻¹) * (g * p.1.base * g⁻¹)⁻¹
        rw [h₁]
        group
      · rw [h₂]
        refine CoendPt.ext ?_ rfl
        change g * (p.2.base * p.1.base) * g⁻¹ = g * p.2.base * g⁻¹ * (g * p.1.base * g⁻¹)
        group⟩ : Hom (leftCoend G ⊗ leftCoend G) (leftCoend G))

/-- The product of the coend of crossed sets on points. -/
theorem rel_leftCoendMul (p₁ p₂ q : CoendPt G) :
    Hom.rel leftCoendMul ((p₁, p₂) : CoendPt G × CoendPt G) q ↔
      p₂.move = p₁.base * p₁.move * p₁.base⁻¹ ∧ q = ⟨p₂.base * p₁.base, p₁.move⟩ := Iff.rfl

end CategoryTheory.CrossedRel
