import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.StateHom
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Maps of the factorizations of marked tangles up to homotopy, of all degrees together

The sums of maps of any parities and quantum degrees that commute with the differentials of the
factorizations of marked tangle codes, taken up to sums of null-homotopic ones, are the morphisms
of a category linear over the rationals. A homogeneous map whose class is zero is null-homotopic by
one homogeneous homotopy.

## Main definitions

* `Marking.IsTotalMorphism`, `Marking.IsTotalNull`;
* `TotalClasses`: the category, with `TotalClasses.ofMap`.

## Main results

* `TotalClasses.isTotalNull_of_ofMap_eq_zero`;
* `Marking.IsTotalNull.isStateNull`.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky

variable {b : ℕ} {D D' D'' : VirtualTangleDiagram b} {μ : Marking D} {μ' : Marking D'}
  {μ'' : Marking D''} {n : ℕ} {p p' : ZMod 2} {q q' : ℤ}

namespace Marking

variable (μ μ' n p q)

/-- A map of parity `p` and quantum degree `q` that commutes with the differentials of the
factorizations. -/
def IsTotalMorphism (g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain) : Prop :=
  μ.IsStateMap μ' n p 0 q g ∧
    μ'.stateTotal n ∘ₗ g = (-1 : ℤ) ^ p.val • g ∘ₗ μ.stateTotal n

/-- A map that is null-homotopic as a map of factorizations. -/
def IsTotalNull (g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain) : Prop :=
  ∃ K, μ.IsStateMap μ' n (p + 1) 0 (q - (n + 1)) K ∧
    g = μ'.stateTotal n ∘ₗ K + (-1 : ℤ) ^ p.val • K ∘ₗ μ.stateTotal n

variable {μ μ' n p q} {g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
  {g' : μ'.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ''.StateChain}

lemma IsStateMap.zero {k : ℤ} :
    μ.IsStateMap μ' n p k q 0 := fun _ _ _ _ _ _ _ _ _ h => absurd (by simp) h

lemma neg_one_pow_val_add (p p' : ZMod 2) :
    (-1 : ℤ) ^ (p + p').val = (-1) ^ p.val * (-1) ^ p'.val := by
  rw [← pow_add, neg_one_pow_eq_pow_mod_two,
    show ∀ p p' : ZMod 2, (p + p').val % 2 = (p.val + p'.val) % 2 by decide,
    ← neg_one_pow_eq_pow_mod_two]

lemma IsTotalMorphism.comp (hg' : μ'.IsTotalMorphism μ'' n p' q' g')
    (hg : μ.IsTotalMorphism μ' n p q g) :
    μ.IsTotalMorphism μ'' n (p + p') (q + q') (g' ∘ₗ g) := by
  refine ⟨hg'.1.comp hg.1 rfl (add_zero 0) rfl, LinearMap.ext fun v => ?_⟩
  have e := LinearMap.congr_fun hg.2 v
  have e' := LinearMap.congr_fun hg'.2 (g v)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at e e' ⊢
  rw [e', e, map_zsmul, smul_smul, neg_one_pow_val_add, mul_comm]

lemma IsTotalNull.comp_morphism (hg' : μ'.IsTotalNull μ'' n p' q' g')
    (hg : μ.IsTotalMorphism μ' n p q g) :
    μ.IsTotalNull μ'' n (p + p') (q + q') (g' ∘ₗ g) := by
  obtain ⟨K, hK, rfl⟩ := hg'
  refine ⟨K ∘ₗ g, hK.comp hg.1 (by ring) (add_zero 0) (by ring), LinearMap.ext fun v => ?_⟩
  have e := LinearMap.congr_fun hg.2 v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply] at e ⊢
  rw [e, map_zsmul, smul_smul, neg_one_pow_val_add, mul_comm]

lemma IsTotalMorphism.comp_null (hg' : μ'.IsTotalMorphism μ'' n p' q' g')
    (hg : μ.IsTotalNull μ' n p q g) :
    μ.IsTotalNull μ'' n (p + p') (q + q') (g' ∘ₗ g) := by
  obtain ⟨K, hK, rfl⟩ := hg
  refine ⟨(-1 : ℤ) ^ p'.val • g' ∘ₗ K,
    (hg'.1.comp hK (by ring) (add_zero 0) (by ring)).zsmul _, LinearMap.ext fun v => ?_⟩
  have e := LinearMap.congr_fun hg'.2 (K v)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply, map_add,
    map_zsmul] at e ⊢
  rw [e, neg_one_pow_val_add]
  rcases neg_one_pow_eq_or ℤ p.val with u | u <;>
    rcases neg_one_pow_eq_or ℤ p'.val with u' | u' <;> rw [u, u'] <;> module

lemma IsTotalNull.add {g₂ : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (hg : μ.IsTotalNull μ' n p q g) (hg₂ : μ.IsTotalNull μ' n p q g₂) :
    μ.IsTotalNull μ' n p q (g + g₂) := by
  obtain ⟨K, hK, rfl⟩ := hg
  obtain ⟨K', hK', rfl⟩ := hg₂
  exact ⟨K + K', hK.add hK', LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add]
    module⟩

lemma IsTotalNull.smul (hg : μ.IsTotalNull μ' n p q g) (r : ℚ) :
    μ.IsTotalNull μ' n p q (r • g) := by
  obtain ⟨K, hK, rfl⟩ := hg
  exact ⟨r • K, hK.smul r, LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, map_rat_smul,
      smul_add]
    module⟩

lemma isTotalNull_zero : μ.IsTotalNull μ' n p q 0 :=
  ⟨0, IsStateMap.zero, by simp⟩

/-- A null map of factorizations is null as a map of complexes of them. -/
lemma IsTotalNull.isStateNull (hg : μ.IsTotalNull μ' n p q g) : μ.IsStateNull μ' n p q g := by
  obtain ⟨K, hK, rfl⟩ := hg
  exact ⟨0, K, IsStateMap.zero, by simp, hK, by simp⟩

variable (μ μ' n)

/-- The sums of maps that commute with the differentials. -/
def totalMorphisms : Submodule ℚ (μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain) :=
  Submodule.span ℚ {g | ∃ p q, μ.IsTotalMorphism μ' n p q g}

/-- The sums of those of them that are null-homotopic. -/
def totalNulls : Submodule ℚ (μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain) :=
  Submodule.span ℚ {g | ∃ p q, μ.IsTotalMorphism μ' n p q g ∧ μ.IsTotalNull μ' n p q g}

variable {μ μ' n}

lemma IsTotalMorphism.mem (hg : μ.IsTotalMorphism μ' n p q g) : g ∈ μ.totalMorphisms μ' n :=
  Submodule.subset_span ⟨p, q, hg⟩

lemma comp_smul_rat (r : ℚ) : g' ∘ₗ (r • g) = r • g' ∘ₗ g :=
  LinearMap.ext fun v => map_rat_smul g' r (g v)

lemma comp_mem_totalMorphisms (hg' : g' ∈ μ'.totalMorphisms μ'' n)
    (hg : g ∈ μ.totalMorphisms μ' n) : g' ∘ₗ g ∈ μ.totalMorphisms μ'' n := by
  induction hg' using Submodule.span_induction with
  | mem g' h' =>
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨_, _, h⟩ := h
      obtain ⟨_, _, h'⟩ := h'
      exact (h'.comp h).mem
    | zero => simp
    | add x y _ _ hx hy => rw [LinearMap.comp_add]; exact add_mem hx hy
    | smul r x _ hx => rw [comp_smul_rat]; exact Submodule.smul_mem _ r hx
  | zero => simp
  | add x y _ _ hx hy => rw [LinearMap.add_comp]; exact add_mem hx hy
  | smul r x _ hx => rw [LinearMap.smul_comp]; exact Submodule.smul_mem _ r hx

lemma comp_mem_totalNulls_left (hg' : g' ∈ μ'.totalNulls μ'' n)
    (hg : g ∈ μ.totalMorphisms μ' n) : g' ∘ₗ g ∈ μ.totalNulls μ'' n := by
  induction hg' using Submodule.span_induction with
  | mem g' h' =>
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨p, q, h⟩ := h
      obtain ⟨p', q', h', hn⟩ := h'
      exact Submodule.subset_span ⟨_, _, h'.comp h, hn.comp_morphism h⟩
    | zero => simp
    | add x y _ _ hx hy => rw [LinearMap.comp_add]; exact add_mem hx hy
    | smul r x _ hx => rw [comp_smul_rat]; exact Submodule.smul_mem _ r hx
  | zero => simp
  | add x y _ _ hx hy => rw [LinearMap.add_comp]; exact add_mem hx hy
  | smul r x _ hx => rw [LinearMap.smul_comp]; exact Submodule.smul_mem _ r hx

lemma comp_mem_totalNulls_right (hg' : g' ∈ μ'.totalMorphisms μ'' n)
    (hg : g ∈ μ.totalNulls μ' n) : g' ∘ₗ g ∈ μ.totalNulls μ'' n := by
  induction hg using Submodule.span_induction with
  | mem g h =>
    induction hg' using Submodule.span_induction with
    | mem g' h' =>
      obtain ⟨p, q, h, hn⟩ := h
      obtain ⟨p', q', h'⟩ := h'
      exact Submodule.subset_span ⟨_, _, h'.comp h, h'.comp_null hn⟩
    | zero => simp
    | add x y _ _ hx hy => rw [LinearMap.add_comp]; exact add_mem hx hy
    | smul r x _ hx => rw [LinearMap.smul_comp]; exact Submodule.smul_mem _ r hx
  | zero => simp
  | add x y _ _ hx hy => rw [LinearMap.comp_add]; exact add_mem hx hy
  | smul r x _ hx => rw [comp_smul_rat]; exact Submodule.smul_mem _ r hx

lemma id_mem_totalMorphisms : LinearMap.id ∈ μ.totalMorphisms μ n :=
  IsTotalMorphism.mem (p := 0) (q := 0) ⟨fun p₀ i j v hv => by simpa using hv, by simp⟩

variable (μ μ') in
/-- The monomials of the images of basis vectors at which a map of parity `p` and degree `q` may
be non-zero. -/
def Shifted (p : ZMod 2) (q : ℤ)
    (x : Σ _ : Finset (Fin D.numCrossings), Σ _ : Finset (Fin μ.numRows), μ.InternalMark →₀ ℕ)
    (n : ℕ) (t : Finset (Fin D'.numCrossings)) (U : Finset (Fin μ'.numRows))
    (a : μ'.InternalMark →₀ ℕ) (e : Fin b →₀ ℕ) : Prop :=
  (U.card : ZMod 2) = (x.2.1.card : ZMod 2) + p ∧ height D' t = height D x.1 ∧
    2 * (e.degree : ℤ) + μ'.stateDegree n t U a = μ.stateDegree n x.1 x.2.1 x.2.2 + q

lemma IsStateMap.shifted_of_ne_zero (hg : μ.IsStateMap μ' n p 0 q g)
    {x : Σ _ : Finset (Fin D.numCrossings), Σ _ : Finset (Fin μ.numRows), μ.InternalMark →₀ ℕ}
    {t : Finset (Fin D'.numCrossings)} {U : Finset (Fin μ'.numRows)} {a : μ'.InternalMark →₀ ℕ}
    {e : Fin b →₀ ℕ} (h : ((g (μ.stateBasis x) t U).coeff a).coeff e ≠ 0) :
    Shifted μ μ' p q x n t U a e := by
  obtain ⟨h₁, h₂, h₃⟩ :=
    hg _ _ _ _ (μ.isStateHomogeneous_stateBasis n x.1 x.2.1 x.2.2) t U a e h
  exact ⟨h₁, by simpa using h₂, h₃⟩

/-- A homogeneous map that is a sum of null maps is null. -/
theorem isTotalNull_of_mem (hg : g ∈ μ.totalNulls μ' n) (hm : μ.IsTotalMorphism μ' n p q g) :
    μ.IsTotalNull μ' n p q g := by
  classical
  suffices h : ∀ g ∈ μ.totalNulls μ' n, ∃ N, μ.IsTotalNull μ' n p q N ∧
      μ.IsStateMap μ' n p 0 q N ∧ ∀ x t U a e, Shifted μ μ' p q x n t U a e →
        ((g (μ.stateBasis x) t U).coeff a).coeff e = ((N (μ.stateBasis x) t U).coeff a).coeff e by
    obtain ⟨N, hN, hNm, hag⟩ := h g hg
    suffices g = N by rwa [this]
    refine μ.stateBasis.ext fun x => funext fun t => funext fun U => ?_
    refine MvPolynomial.ext _ _ fun a => MvPolynomial.ext _ _ fun e => ?_
    by_cases hs : Shifted μ μ' p q x n t U a e
    · exact hag x t U a e hs
    · rw [by_contra fun hne => hs (hm.1.shifted_of_ne_zero hne),
        by_contra fun hne => hs (hNm.shifted_of_ne_zero hne)]
  intro g hg
  induction hg using Submodule.span_induction with
  | mem g h =>
    obtain ⟨p', q', h, hn⟩ := h
    by_cases hpq : p' = p ∧ q' = q
    · obtain ⟨rfl, rfl⟩ := hpq
      exact ⟨g, hn, h.1, fun _ _ _ _ _ _ => rfl⟩
    · refine ⟨0, isTotalNull_zero, IsStateMap.zero, fun x t U a e hs => ?_⟩
      refine (by_contra fun hne => hpq ?_ : ((g (μ.stateBasis x) t U).coeff a).coeff e = 0).trans
        (by simp)
      obtain ⟨h₁, -, h₃⟩ := h.1.shifted_of_ne_zero hne
      exact ⟨add_left_cancel (h₁.symm.trans hs.1), by linarith [h₃, hs.2.2]⟩
  | zero => exact ⟨0, isTotalNull_zero, IsStateMap.zero, fun _ _ _ _ _ _ => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hN, hm, hag⟩ := hx
    obtain ⟨N', hN', hm', hag'⟩ := hy
    exact ⟨N + N', hN.add hN', hm.add hm', fun z t U a e hs => by
      simp only [LinearMap.add_apply, Pi.add_apply, MvPolynomial.coeff_add,
        hag z t U a e hs, hag' z t U a e hs]⟩
  | smul r x _ hx =>
    obtain ⟨N, hN, hm, hag⟩ := hx
    exact ⟨r • N, hN.smul r, hm.smul r, fun z t U a e hs => by
      simp only [LinearMap.smul_apply, Pi.smul_apply, MvPolynomial.coeff_smul,
        hag z t U a e hs]⟩

end Marking

/-- Marked tangle codes with `b` boundary points, as the objects of the category of classes of
maps of factorizations of all degrees. -/
structure TotalClasses (b n : ℕ) where
  /-- The code. -/
  code : VirtualTangleDiagram b
  /-- The marking. -/
  marking : Marking code

namespace TotalClasses

-- the rational structure on the sums is found one pending instance deeper than by default
set_option maxSynthPendingDepth 4

open Marking

variable {X Y Z : TotalClasses b n}

/-- The classes of maps. -/
abbrev Hom' (X Y : TotalClasses b n) : Type :=
  ↥(X.marking.totalMorphisms Y.marking n) ⧸
    (X.marking.totalNulls Y.marking n).comap (X.marking.totalMorphisms Y.marking n).subtype

/-- Composition of classes. -/
def comp' (f : Hom' X Y) (g : Hom' Y Z) : Hom' X Z :=
  Quotient.liftOn₂' f g
    (fun f g => Submodule.Quotient.mk ⟨g.1 ∘ₗ f.1, comp_mem_totalMorphisms g.2 f.2⟩)
    fun f g f' g' hf hg => by
      rw [Submodule.quotientRel_def] at hf hg
      refine (Submodule.Quotient.eq _).2 ?_
      show g.1 ∘ₗ f.1 - g'.1 ∘ₗ f'.1 ∈ X.marking.totalNulls Z.marking n
      rw [show g.1 ∘ₗ f.1 - g'.1 ∘ₗ f'.1 = g.1 ∘ₗ (f.1 - f'.1) + (g.1 - g'.1) ∘ₗ f'.1 by
        rw [LinearMap.comp_sub, LinearMap.sub_comp, sub_add_sub_cancel]]
      exact add_mem (comp_mem_totalNulls_right g.2 hf) (comp_mem_totalNulls_left hg f'.2)

instance : Category (TotalClasses b n) where
  Hom := Hom'
  id X := Submodule.Quotient.mk ⟨LinearMap.id, id_mem_totalMorphisms⟩
  comp := comp'
  id_comp := by rintro X Y ⟨f⟩; rfl
  comp_id := by rintro X Y ⟨f⟩; rfl
  assoc := by rintro W X Y Z ⟨f⟩ ⟨g⟩ ⟨h⟩; rfl

instance : Preadditive (TotalClasses b n) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Hom' X Y))
  add_comp := by
    rintro X Y Z ⟨f⟩ ⟨f'⟩ ⟨g⟩
    exact congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.comp_add f.1 f'.1 g.1))
  comp_add := by
    rintro X Y Z ⟨f⟩ ⟨g⟩ ⟨g'⟩
    exact congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.add_comp f.1 g'.1 g.1))

instance : Linear ℚ (TotalClasses b n) where
  homModule X Y := inferInstanceAs (Module ℚ (Hom' X Y))
  smul_comp := by
    rintro X Y Z r ⟨f⟩ ⟨g⟩
    exact congrArg Submodule.Quotient.mk (Subtype.ext (comp_smul_rat (g' := g.1) (g := f.1) r))
  comp_smul := by
    rintro X Y Z ⟨f⟩ r ⟨g⟩
    exact congrArg Submodule.Quotient.mk (Subtype.ext (LinearMap.smul_comp r g.1 f.1))

/-- The class of a map. -/
def ofMap (g : X.marking.StateChain →ₗ[MvPolynomial (Fin b) ℚ] Y.marking.StateChain)
    (hg : g ∈ X.marking.totalMorphisms Y.marking n) : X ⟶ Y :=
  (Submodule.Quotient.mk ⟨g, hg⟩ : Hom' X Y)

lemma ofMap_comp {g : X.marking.StateChain →ₗ[MvPolynomial (Fin b) ℚ] Y.marking.StateChain}
    {g' : Y.marking.StateChain →ₗ[MvPolynomial (Fin b) ℚ] Z.marking.StateChain}
    (hg : g ∈ X.marking.totalMorphisms Y.marking n)
    (hg' : g' ∈ Y.marking.totalMorphisms Z.marking n) :
    ofMap g hg ≫ ofMap g' hg' = ofMap (g' ∘ₗ g) (comp_mem_totalMorphisms hg' hg) :=
  rfl

/-- A homogeneous map whose class is zero is null. -/
theorem isTotalNull_of_ofMap_eq_zero
    {g : X.marking.StateChain →ₗ[MvPolynomial (Fin b) ℚ] Y.marking.StateChain}
    (hg : X.marking.IsTotalMorphism Y.marking n p q g) (h : ofMap g hg.mem = 0) :
    X.marking.IsTotalNull Y.marking n p q g :=
  isTotalNull_of_mem (show (⟨g, hg.mem⟩ : ↥(X.marking.totalMorphisms Y.marking n)) ∈
      (X.marking.totalNulls Y.marking n).comap (X.marking.totalMorphisms Y.marking n).subtype from
    (Submodule.Quotient.mk_eq_zero _).1 (show Submodule.Quotient.mk _ = 0 from h)) hg

end TotalClasses

end Canon.LinkHomology.KhovanovRozansky

end
