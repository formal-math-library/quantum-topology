import Canon.Lemmas.Soergel.Singular.Hochschild.Strands
import Canon.Lemmas.Soergel.Singular.Web.TensorRings
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.FlagRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.RingPieceMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WordTerms

/-!
# The terms of a complex that is extended to all strands

The complex of a coloured braid word is extended to all strands, if it is tensored with the
polynomial rings on both sides. The terms are then the rings of the open webs for all levels, after
the strands of the two outer edges are split.

## Main definitions

* `WebsterWilliamson.strandsWeb`: the open webs with split outer edges.
* `WebsterWilliamson.IsStrandsTerms`: isomorphisms with these properties.

## Main results

* `WebsterWilliamson.exists_strandsComplex_equiv`: the terms of the extension of a complex whose
  terms are rings of webs.
* `WebsterWilliamson.IsWordTerms.exists_isStrandsTerms`: the terms of the extension of the complex
  of a word.
-/

open Soergel Soergel.Singular Soergel.GradedBimoduleComplex Braid Braid.BraidGroup MvPolynomial

noncomputable section

namespace WebsterWilliamson

variable {k : Type} [CommRing k] {n N : ℕ} {μ ν : Fin n → ℕ}

theorem regularBlock_xr (hN : ∑ a, μ a = N) (y : ColourVar μ) (m : (regularBlock k μ hN).carrier) :
    (regularBlockElt k μ hN).symm ((regularBlock k μ hN).xr y m) =
      cableVar k μ hN y * (regularBlockElt k μ hN).symm m := by
  obtain ⟨f, rfl⟩ := (regularBlockElt k μ hN).surjective m
  have h := regularBlock_rightAct (hN := hN) (X y) f
  rw [rightAct_X, aeval_X] at h
  rw [h, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

theorem blockRegular_xl (hN : ∑ a, μ a = N) (y : ColourVar μ) (m : (blockRegular k μ hN).carrier) :
    (blockRegularElt k μ hN).symm ((blockRegular k μ hN).xl y m) =
      cableVar k μ hN y * (blockRegularElt k μ hN).symm m := by
  obtain ⟨f, rfl⟩ := (blockRegularElt k μ hN).surjective m
  have h := blockRegular_leftAct (hN := hN) (X y) f
  rw [leftAct_X, aeval_X] at h
  rw [h, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

theorem regularBlock_sign (hN : ∑ a, μ a = N) (m : (regularBlock k μ hN).carrier) :
    (regularBlock k μ hN).sign m = m := by
  induction m using Internal.induction_of_isInternal _ (regularBlock k μ hN).isInternal with
  | zero => exact map_zero _
  | mem q m hm =>
    rw [sign_of_mem _ hm]
    obtain h | h := eq_or_ne q.2 0
    · simp [h]
    · have hm : (regularBlockElt k μ hN).symm m ∈ if q.2 = 0 then
        weightedHomogeneousSubmodule k (BimoduleComplex.twoWeight N) q.1 else ⊥ := hm
      rw [if_neg h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hm
      rw [hm, smul_zero]
  | add x y hx hy => rw [map_add, hx, hy]

section Terms

/-- The differential of a complex that is extended to all strands. -/
theorem strandsComplex_d [IsDomain k] (hN : ∑ a, μ a = N) (hN' : ∑ a, ν a = N)
    {M : GradedBimoduleComplex k (colourWeight μ) (colourWeight ν)} (f m g) :
    (strandsComplex hN hN' M).d (tmul _ _ (tmul _ _ f m) g) =
      tmul _ (blockRegular k ν hN') (tmul (regularBlock k μ hN) M f (M.d m)) g := by
  have h₁ : (regularBlock k μ hN).d f = 0 := rfl
  have h₂ : (blockRegular k ν hN').d g = 0 := rfl
  refine (tensor_d_tmul _ _ _ _).trans ?_
  rw [h₂, tmul_zero, add_zero, tensor_d_tmul, h₁, zero_tmul, zero_add, regularBlock_sign]

/-- A property of pure tensors that is kept by sums holds everywhere. -/
theorem strandsComplex_induction [IsDomain k] {hN : ∑ a, μ a = N} {hN' : ∑ a, ν a = N}
    {M : GradedBimoduleComplex k (colourWeight μ) (colourWeight ν)}
    {motive : (strandsComplex hN hN' M).carrier → Prop}
    (tmul : ∀ f m g, motive (tmul _ _ (tmul _ _ (regularBlockElt k μ hN f) m)
      (blockRegularElt k ν hN' g)))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (x : (strandsComplex hN hN' M).carrier) :
    motive x := by
  induction x using tensor_induction with
  | tmul t g =>
    induction t using tensor_induction with
    | tmul f m => exact tmul f m g
    | add x y hx hy =>
      rw [add_tmul]
      exact add _ _ hx hy
  | add x y hx hy => exact add x y hx hy

theorem regularBlockElt_mem_piece_iff {hN : ∑ a, μ a = N} {p b : ℤ} {f : MvPolynomial (Fin N) k} :
    regularBlockElt k μ hN f ∈ (regularBlock k μ hN).piece p b ↔
      f ∈ if b = 0 then weightedHomogeneousSubmodule k (BimoduleComplex.twoWeight N) p else ⊥ :=
  .rfl

theorem blockRegularElt_mem_piece_iff {hN : ∑ a, μ a = N} {p b : ℤ} {f : MvPolynomial (Fin N) k} :
    blockRegularElt k μ hN f ∈ (blockRegular k μ hN).piece p b ↔
      f ∈ if b = 0 then weightedHomogeneousSubmodule k (BimoduleComplex.twoWeight N) p else ⊥ :=
  .rfl

/-- The elements of one degree. -/
theorem strandsComplex_piece_le [IsDomain k] {hN : ∑ a, μ a = N} {hN' : ∑ a, ν a = N}
    {M : GradedBimoduleComplex k (colourWeight μ) (colourWeight ν)}
    {S : Submodule k (strandsComplex hN hN' M).carrier} {p b : ℤ}
    (h : ∀ a c f m g, IsWeightedHomogeneous (BimoduleComplex.twoWeight N) f a → m ∈ M.piece c b →
      IsWeightedHomogeneous (BimoduleComplex.twoWeight N) g (p - a - c) →
        tmul _ _ (tmul _ _ (regularBlockElt k μ hN f) m) (blockRegularElt k ν hN' g) ∈ S) :
    (strandsComplex hN hN' M).piece p b ≤ S := by
  refine tensor_piece_le _ _ fun a c t g ht hg ↦ ?_
  obtain ⟨g, rfl⟩ := (blockRegularElt k ν hN').surjective g
  rw [blockRegularElt_mem_piece_iff] at hg
  split_ifs at hg with hc
  · refine tensor_piece_le _ _ (S := S.comap ((tmulₗ _ _).flip (blockRegularElt k ν hN' g)))
      (fun a' c' f m hf hm ↦ ?_) ht
    obtain ⟨f, rfl⟩ := (regularBlockElt k μ hN).surjective f
    rw [regularBlockElt_mem_piece_iff] at hf
    split_ifs at hf with hc'
    · obtain rfl : b = c := by omega
      obtain rfl := hc'
      rw [sub_zero] at hm
      refine h a' (a - a') f m g hf hm ?_
      rwa [sub_sub, add_sub_cancel]
    · rw [(Submodule.mem_bot k).1 hf, map_zero, zero_tmul]
      exact zero_mem _
  · rw [(Submodule.mem_bot k).1 hg, map_zero, GradedBimoduleComplex.tmul_zero]
    exact zero_mem _

variable [IsDomain k] (hN : ∑ a, μ a = N) (hN' : ∑ a, ν a = N)
  {M : GradedBimoduleComplex k (colourWeight μ) (colourWeight ν)} {Ξ : Type} [Finite Ξ]
  {W : Ξ → Web N} [∀ I, Fintype (W I).Edge] (e : M.carrier ≃ₗ[k] ∀ I, (W I).ring k)
  {x₀ x₁ : ∀ I, (W I).Edge}
  (h₀ : ∀ I p, p ∈ blockInvariants k ((W I).edge (x₀ I)) ↔ p ∈ blockInvariants k (cableBlock μ hN))
  (h₁ : ∀ I p, p ∈ blockInvariants k ((W I).edge (x₁ I)) ↔ p ∈ blockInvariants k (cableBlock ν hN'))
  (hl : ∀ y m I, e (M.xl y m) I = (W I).edgeClass k (x₀ I) ⟨cableVar k μ hN y,
    (h₀ I _).2 (blockVar_mem_blockInvariants _ y)⟩ * e m I)
  (hr : ∀ y m I, e (M.xr y m) I = (W I).edgeClass k (x₁ I) ⟨cableVar k ν hN' y,
    (h₁ I _).2 (blockVar_mem_blockInvariants _ y)⟩ * e m I)

include hl in
/-- The terms of a complex that is extended to all strands on the left. -/
theorem exists_regularBlock_tensor_equiv :
    ∃ E : ((regularBlock k μ hN).tensor M).carrier ≃ₗ[k] ∀ I, ((W I).flagsAt {x₀ I}).ring k,
      ∀ f m I, E (tmul _ _ (regularBlockElt k μ hN f) m) I =
        Web.polynomialClass (Web.injective_flagsAt (Set.mem_singleton (x₀ I))) f *
          ((W I).fromFlagsAt {x₀ I}).ringMap k (e m I) := by
  have key (I) := ((W I).isSplitEdge_fromFlagsAt (x₀ I)).exists_balancedEquiv
    (v := cableVar k μ hN) (fun y ↦ (h₀ I _).2 (blockVar_mem_blockInvariants _ y)) (fun y ↦ rfl)
      fun p hp ↦ exists_aeval_blockVar_eq _ (card_cableBlock μ hN) ((h₀ I p).1 hp)
  choose E hE hE' using fun I ↦ (key I).1
  obtain ⟨E', h⟩ := exists_tensor_equiv (p := fun _ ↦ ()) (q := id)
    ⟨fun _ _ h ↦ congrArg Prod.snd h, fun q ↦ ⟨q.2, rfl⟩⟩
      ((regularBlockElt k μ hN).symm ≪≫ₗ (LinearEquiv.funUnique Unit k _).symm) e
        (r := fun _ ↦ cableVar k μ hN) (fun y m _ ↦ regularBlock_xr hN y m) hl E
  exact ⟨E', fun f m I ↦ (h _ m I).trans ((map_mul (E I) _ _).trans
    (congrArg₂ (· * ·) (hE I f) (hE' I _)))⟩

variable (h₂ : ∀ I, x₀ I ≠ x₁ I)

include hl hr h₂ in
/-- The terms of a complex that is extended to all strands. -/
theorem exists_strandsComplex_equiv :
    ∃ E : (strandsComplex hN hN' M).carrier ≃ₗ[k] ∀ I, ((W I).flagsAt {x₀ I, x₁ I}).ring k,
      ∀ f m g I, E (tmul _ _ (tmul _ _ (regularBlockElt k μ hN f) m)
        (blockRegularElt k ν hN' g)) I =
        Web.polynomialClass (Web.injective_flagsAt (Set.mem_insert (x₀ I) _)) f *
          ((W I).fromFlagsAt {x₀ I, x₁ I}).ringMap k (e m I) *
            Web.polynomialClass (Web.injective_flagsAt (Set.mem_insert_of_mem (x₀ I)
              (Set.mem_singleton (x₁ I)))) g := by
  obtain ⟨E, hE⟩ := exists_regularBlock_tensor_equiv hN e h₀ hl
  have h₃ (I) : ((W I).flagsAt {x₀ I}).edge (x₁ I) = (W I).edge (x₁ I) :=
    Web.flagsAt_edge_of_notMem (s := {x₀ I}) (h₂ I).symm
  have h₄ (I p) : p ∈ blockInvariants k (((W I).flagsAt {x₀ I}).edge (x₁ I)) ↔
      p ∈ blockInvariants k (cableBlock ν hN') := h₃ I ▸ h₁ I p
  let r (I) (y : ColourVar ν) := ((W I).fromFlagsAt {x₀ I}).ringMap k
    ((W I).edgeClass k (x₁ I) ⟨cableVar k ν hN' y,
      (h₁ I _).2 (blockVar_mem_blockInvariants _ y)⟩)
  have key (I) := (Web.isSplitEdge_flagsAtMap (x₀ I) (x₁ I)).exists_balancedEquiv
    (v := cableVar k ν hN') (r := r I) (fun y ↦ (h₄ I _).2 (blockVar_mem_blockInvariants _ y))
      (fun y ↦ ((W I).fromFlagsAt {x₀ I}).ringMap_edgeClass (x₁ I) _ _)
        fun p hp ↦ exists_aeval_blockVar_eq _ (card_cableBlock ν hN') ((h₄ I p).1 hp)
  choose E₁ hE₁ hE₁' using fun I ↦ (key I).2
  have hr' (y t I) : E (((regularBlock k μ hN).tensor M).xr y t) I = r I y * E t I := by
    induction t using tensor_induction with
    | tmul f m =>
      obtain ⟨f, rfl⟩ := (regularBlockElt k μ hN).surjective f
      rw [tensor_xr_tmul, hE, hE, hr, map_mul, mul_left_comm]
    | add s t hs ht => rw [map_add, map_add, Pi.add_apply, hs, ht, map_add, Pi.add_apply, mul_add]
  obtain ⟨E', h⟩ := exists_tensor_equiv (p := id) (q := fun _ ↦ ())
    ⟨fun _ _ h ↦ congrArg Prod.fst h, fun q ↦ ⟨q.1, rfl⟩⟩ E
      ((blockRegularElt k ν hN').symm ≪≫ₗ (LinearEquiv.funUnique Unit k _).symm)
        (l := fun _ ↦ cableVar k ν hN') hr' (fun y m _ ↦ blockRegular_xl hN' y m) E₁
  refine ⟨E', fun f m g I ↦ (h _ _ I).trans ((map_mul (E₁ I) _ _).trans
    (congrArg₂ (· * ·) ((hE₁ I _).trans ?_) (hE₁' I _)))⟩
  refine (congrArg _ (hE f m I)).trans ((map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ ?_))
  · exact (Web.flagsAtMap _).ringMap_edgeClass (x₀ I) _ _
  · exact (Web.Hom.ringMap_comp ((W I).fromFlagsAt {x₀ I}) (Web.flagsAtMap _) (e m I)).symm

end Terms

section Multipliers

variable {V V' : Type*} [CommRing V] [Algebra k V] [CommRing V'] [Algebra k V']

/-- It is enough to know the variables. -/
theorem mem_multipliers_of_X {f : V →ₗ[k] V'} {φ : MvPolynomial (Fin N) k →ₐ[k] V}
    {φ' : MvPolynomial (Fin N) k →ₐ[k] V'} (h : ∀ s, (φ (X s), φ' (X s)) ∈ multipliers f)
    (p : MvPolynomial (Fin N) k) : (φ p, φ' p) ∈ multipliers f := by
  have : Algebra.adjoin k (Set.range X) ≤ (multipliers f).comap (φ.prod φ') :=
    Algebra.adjoin_le (Set.range_subset_iff.2 h)
  exact this (adjoin_range_X (σ := Fin N) (R := k) ▸ Algebra.mem_top)

/-- The total differential commutes with multiplication by elements with which the map of every
letter commutes. -/
theorem levelDiff_mul {w : List (Fin (n - 1) × Bool)} {V : Levels μ w → Type*}
    [∀ I, CommRing (V I)] [∀ I, Algebra k (V I)] {f : Fin w.length → ∀ I J, V I →ₗ[k] V J}
    {a : ∀ I, V I} (h : ∀ t I J, (a I, a J) ∈ multipliers (f t I J)) (y : ∀ I, V I) :
    levelDiff f (a * y) = a * levelDiff f y := by
  replace h (t I J v) : f t I J (a I * v) = a J * f t I J v := h t I J v
  ext J
  simp [levelDiff, Finset.mul_sum, h]

end Multipliers

section Words

variable [IsDomain k] {w : List (Fin (n - 1) × Bool)}

variable (N μ w) in
/-- The open web of a word at given levels, after the strands of the two outer edges are split. -/
abbrev strandsWeb (I : Levels μ w) : Web N :=
  (levelWeb N μ w I).flagsAt {(0 : Fin (2 * w.length + 2)), Fin.last _}

namespace strandsWeb

variable (k) (I : Levels μ w)

/-- The polynomials in the variables of the first edge. -/
def leftClass : MvPolynomial (Fin N) k →ₐ[k] (strandsWeb N μ w I).ring k :=
  Web.polynomialClass (Web.injective_flagsAt (Set.mem_insert (0 : Fin (2 * w.length + 2)) _))

/-- The polynomials in the variables of the last edge. -/
def rightClass : MvPolynomial (Fin N) k →ₐ[k] (strandsWeb N μ w I).ring k :=
  Web.polynomialClass (Web.injective_flagsAt (Set.mem_insert_of_mem (0 : Fin (2 * w.length + 2))
    (Set.mem_singleton (Fin.last (2 * w.length + 1)))))

/-- The ring before the strands are split. -/
def inner : (levelWeb N μ w I).ring k →ₐ[k] (strandsWeb N μ w I).ring k :=
  ((levelWeb N μ w I).fromFlagsAt _).ringMap k

variable {k} {p : ℤ} {f : MvPolynomial (Fin N) k}

omit [IsDomain k] in
theorem leftClass_mem (hf : IsWeightedHomogeneous (BimoduleComplex.twoWeight N) f p) :
    leftClass k I f ∈ (strandsWeb N μ w I).ringPiece k p :=
  Web.edgeClass_mem_ringPiece hf

omit [IsDomain k] in
theorem rightClass_mem (hf : IsWeightedHomogeneous (BimoduleComplex.twoWeight N) f p) :
    rightClass k I f ∈ (strandsWeb N μ w I).ringPiece k p :=
  Web.edgeClass_mem_ringPiece hf

theorem inner_mem {x : (levelWeb N μ w I).ring k} (hx : x ∈ (levelWeb N μ w I).ringPiece k p) :
    inner k I x ∈ (strandsWeb N μ w I).ringPiece k p :=
  Web.Hom.ringMap_mem_ringPiece _ hx

end strandsWeb

/-- A linear map for one letter that commutes with multiplication by the variables of the outer
edges. -/
structure IsStrandsMap (t : Fin w.length) {I J : Levels μ w} {V V' : Type*} [CommRing V]
    [Algebra k V] [CommRing V'] [Algebra k V'] (φ : (strandsWeb N μ w I).ring k →ₐ[k] V)
    (φ' : (strandsWeb N μ w J).ring k →ₐ[k] V') (f : V →ₗ[k] V') : Prop where
  isLetterMap : IsLetterMap t (φ.comp (strandsWeb.inner k I)) (φ'.comp (strandsWeb.inner k J)) f
  left (s : Fin N) :
    (φ (strandsWeb.leftClass k I (X s)), φ' (strandsWeb.leftClass k J (X s))) ∈ multipliers f
  right (s : Fin N) :
    (φ (strandsWeb.rightClass k I (X s)), φ' (strandsWeb.rightClass k J (X s))) ∈ multipliers f

variable {hN : ∑ a, μ a = N}

variable (hN) in
/-- The terms of the complex of a word that is extended to all strands are the rings of the open
webs for all levels, after the strands of the outer edges are split. The differential is the sum of
the maps of the letters, also after homomorphisms to other rings. -/
structure IsStrandsTerms (e : (strandsComplex hN (sum_endColours μ hN w)
    (braidComplex k μ w)).carrier ≃ₗ[k] ∀ I : Levels μ w, (strandsWeb N μ w I).ring k) : Prop where
  xl (s m I) : e ((strandsComplex _ _ (braidComplex k μ w)).xl s m) I =
    strandsWeb.leftClass k I (X s) * e m I
  xr (s m I) : e ((strandsComplex _ _ (braidComplex k μ w)).xr s m) I =
    strandsWeb.rightClass k I (X s) * e m I
  mem {m : (strandsComplex hN (sum_endColours μ hN w) (braidComplex k μ w)).carrier} {p b : ℤ}
    (hm : m ∈ (strandsComplex _ _ (braidComplex k μ w)).piece p b) (I) :
      (b = I.degree → e m I ∈ (strandsWeb N μ w I).ringPiece k (p - I.shift)) ∧
        (b ≠ I.degree → e m I = 0)
  levelDiff_apply {V : Levels μ w → Type} [∀ I, CommRing (V I)] [∀ I, Algebra k (V I)]
    {φ : ∀ I, (strandsWeb N μ w I).ring k →ₐ[k] V I} {f : Fin w.length → ∀ I J, V I →ₗ[k] V J}
    (hf : ∀ t I J, I.IsStep t J → IsStrandsMap t (φ I) (φ J) (f t I J))
    (hf' : ∀ t I J, ¬ I.IsStep t J → f t I J = 0) (m J) : levelDiff f (fun I ↦ φ I (e m I)) J =
      φ J (e ((strandsComplex _ _ (braidComplex k μ w)).d m) J)

/-- **The terms of the complex of a word** that is extended to all strands. -/
theorem IsWordTerms.exists_isStrandsTerms {e : (braidComplex k μ w).carrier ≃ₗ[k]
    ∀ I : Levels μ w, (levelWeb N μ w I).ring k} (he : IsWordTerms hN e) :
    ∃ e' : (strandsComplex hN (sum_endColours μ hN w) (braidComplex k μ w)).carrier ≃ₗ[k]
      ∀ I : Levels μ w, (strandsWeb N μ w I).ring k, IsStrandsTerms hN e' := by
  obtain ⟨E, hE⟩ := exists_strandsComplex_equiv hN (sum_endColours μ hN w) e
    (x₀ := fun I ↦ (0 : Fin (2 * w.length + 2))) (x₁ := fun I ↦ Fin.last (2 * w.length + 1))
    (fun I p ↦ ⟨fun h ↦ blockInvariants_mono (fun _ _ ↦ (levelWeb.edge_zero_eq_iff hN I).2) h,
      fun h ↦ blockInvariants_mono (fun _ _ ↦ (levelWeb.edge_zero_eq_iff hN I).1) h⟩)
    (fun I p ↦ ⟨fun h ↦ blockInvariants_mono (fun _ _ ↦ (levelWeb.edge_last_eq_iff hN I).2) h,
      fun h ↦ blockInvariants_mono (fun _ _ ↦ (levelWeb.edge_last_eq_iff hN I).1) h⟩)
    he.xl he.xr fun I h ↦ absurd congr(($h : Fin (2 * w.length + 2)).val) (by simp)
  replace hE (f m g) (I : Levels μ w) : E (tmul _ _ (tmul _ _ (regularBlockElt k μ hN f) m)
      (blockRegularElt k _ (sum_endColours μ hN w) g)) I =
      strandsWeb.leftClass k I f * strandsWeb.inner k I (e m I) * strandsWeb.rightClass k I g :=
    hE f m g I
  refine ⟨E, fun s m I ↦ ?_, fun s m I ↦ ?_, ?_, ?_⟩
  · induction m using strandsComplex_induction with
    | tmul f m g =>
      refine (hE (X s * f) m g I).trans ?_
      rw [map_mul (strandsWeb.leftClass k I), hE]
      ring
    | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy, map_add, Pi.add_apply, mul_add]
  · induction m using strandsComplex_induction with
    | tmul f m g =>
      refine (hE f m (X s * g) I).trans ?_
      rw [map_mul (strandsWeb.rightClass k I), hE]
      ring
    | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy, map_add, Pi.add_apply, mul_add]
  · refine fun {m p b} hm I ↦ ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
    · refine strandsComplex_piece_le (S := ((strandsWeb N μ w I).ringPiece k (p - I.shift)).comap
        (LinearMap.proj I ∘ₗ E.toLinearMap)) (fun a c f m g hf hm hg ↦ ?_) hm
      have h := Web.mul_mem_ringPiece (Web.mul_mem_ringPiece (strandsWeb.leftClass_mem I hf)
        (strandsWeb.inner_mem I ((he.mem hm I).1 hb))) (strandsWeb.rightClass_mem I hg)
      rw [← hE, show a + (c - I.shift) + (p - a - c) = p - I.shift by ring] at h
      exact h
    · refine strandsComplex_piece_le (S := LinearMap.ker (LinearMap.proj I ∘ₗ E.toLinearMap))
        (fun a c f m g hf hm hg ↦ (hE f m g I).trans ?_) hm
      rw [(he.mem hm I).2 hb, map_zero, mul_zero, zero_mul]
  · intro V _ _ φ f hf hf' m J
    let a (p q) (I : Levels μ w) : (strandsWeb N μ w I).ring k :=
      strandsWeb.leftClass k I p * strandsWeb.rightClass k I q
    have ha (p q t I J) : (φ I (a p q I), φ J (a p q J)) ∈ multipliers (f t I J) := by
      by_cases h : I.IsStep t J
      · simpa [a] using mul_mem (mem_multipliers_of_X (φ := (φ I).comp (strandsWeb.leftClass k I))
          (φ' := (φ J).comp (strandsWeb.leftClass k J)) (hf t I J h).left p)
          (mem_multipliers_of_X (φ := (φ I).comp (strandsWeb.rightClass k I))
            (φ' := (φ J).comp (strandsWeb.rightClass k J)) (hf t I J h).right q)
      · intro v
        simp [hf' t I J h]
    replace hE (p m q I) : E (tmul _ _ (tmul _ _ (regularBlockElt k μ hN p) m)
        (blockRegularElt k _ (sum_endColours μ hN w) q)) I =
          a p q I * strandsWeb.inner k I (e m I) := by
      rw [hE, mul_right_comm]
    induction m using strandsComplex_induction with
    | tmul p m q =>
      rw [strandsComplex_d, hE]
      simp_rw [hE, map_mul]
      refine (congrFun (levelDiff_mul (ha p q) _) J).trans (congrArg (φ J (a p q J) * ·) ?_)
      exact he.levelDiff_apply (φ := fun I ↦ (φ I).comp (strandsWeb.inner k I))
        (fun t I J h ↦ (hf t I J h).isLetterMap) hf' m J
    | add x y hx hy =>
      simp only [map_add, Pi.add_apply, ← hx, ← hy]
      exact congrFun (map_add (levelDiff f) _ _) J

end Words

end WebsterWilliamson
