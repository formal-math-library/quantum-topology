import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Comparison
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Gauge
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Words
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# The mates of the crossings of an interchange

When the zigzags hold, the mate of a plain interchange of upward strands is the interchange of an
upward with a downward strand. The mate of one that carries a polynomial in the dots is followed
by the same polynomial, in which the dot of the turned strand becomes its mate.

## Main statements

* `Canon.TwoKacMoody.Action.Interchange.isIso_mate_crossings`,
  `Canon.TwoKacMoody.Action.Interchange.isIso_symm_mate_crossings`: the mates are invertible.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.TwoKacMoody.Action

open SignedIndex MixedCrossings

universe u v w z

variable {k : Type z} [CommRing k] {D : Type v} [Category.{w} D] [Preadditive D] [Linear k D]
  {I : Type u} {A : Action k D I}

/-- A dot below a cap becomes a mate of the dot after the strand is turned. -/
lemma unit_map_dot {i : I} {Y W : D}
    (hz : (A.G (pos i)).map (A.unitApp i Y) ≫ A.counitApp i ((A.G (pos i)).obj Y) = 𝟙 _)
    (f : (A.G (pos i)).obj Y ⟶ W) :
    A.unitApp i Y ≫ (A.G (neg i)).map ((A.dot i).app Y ≫ f) =
      (A.unitApp i Y ≫ (A.G (neg i)).map f) ≫ A.mateDot i W := by
  rw [Category.assoc, mateDot_naturality, Functor.map_comp]
  show _ = A.unitApp i Y ≫ (A.unitApp i ((A.G (neg i)).obj ((A.G (pos i)).obj Y)) ≫
    (A.G (neg i)).map ((A.dot i).app _ ≫ A.counitApp i ((A.G (pos i)).obj Y))) ≫
      (A.G (neg i)).map f
  rw [Category.assoc, unitApp_naturality_assoc, ← Functor.map_comp_assoc, ← Category.assoc
    ((A.G (pos i)).map _), (A.dot i).naturality, Category.assoc, hz, Category.comp_id]

/-- Dots below a cap become mates of dots after the strand is turned. -/
lemma unit_map_dotPow {i : I} {Y W : D}
    (hz : (A.G (pos i)).map (A.unitApp i Y) ≫ A.counitApp i ((A.G (pos i)).obj Y) = 𝟙 _) (n : ℕ)
    (f : (A.G (pos i)).obj Y ⟶ W) :
    A.unitApp i Y ≫ (A.G (neg i)).map ((A.dotPow i n).app Y ≫ f) =
      (A.unitApp i Y ≫ (A.G (neg i)).map f) ≫
        (End.of (A.mateDot i W) ^ n : End _) := by
  induction n generalizing f with
  | zero =>
    rw [pow_zero, End.one_def, Category.comp_id]
    exact congrArg (fun x => A.unitApp i Y ≫ (A.G (neg i)).map x) (Category.id_comp f)
  | succ n ih =>
    rw [dotPow_succ_app, Category.assoc, ih, unit_map_dot hz, pow_succ, End.mul_def,
      Category.assoc]

/-- The mate of the dot is nilpotent where the dot is. -/
lemma isNilpotent_mateDot {i : I} {M : D}
    (hn : IsNilpotent (End.of ((A.dot i).app ((A.G (neg i)).obj M))))
    (hp : (A.G (pos i)).map (A.unitApp i ((A.G (neg i)).obj M)) ≫
      A.counitApp i ((A.G (pos i)).obj ((A.G (neg i)).obj M)) = 𝟙 _)
    (hz : A.unitApp i ((A.G (neg i)).obj M) ≫ (A.G (neg i)).map (A.counitApp i M) = 𝟙 _) :
    IsNilpotent (End.of (A.mateDot i M)) := by
  obtain ⟨n, hn⟩ := hn
  refine ⟨n, ?_⟩
  rw [← dotPow_app_eq_pow] at hn
  have h := unit_map_dotPow hp n (A.counitApp i M)
  rw [hz, Category.id_comp, show (A.dotPow i n).app ((A.G (neg i)).obj M) = 0 from hn,
    Limits.zero_comp, Functor.map_zero, Limits.comp_zero] at h
  exact h.symm

namespace Interchange

variable {B : Action k D I} {Q : I → I → MvPolynomial (Fin 2) k} (K : Interchange A B)
  (hiso : ∀ i M, IsIso (dotSub A B i M))

/-- The mate of the inverse interchange of upward strands is the interchange with a downward
strand. -/
lemma unit_back_counit (i j : I) (M : D)
    (hz : B.unitApp j ((B.G (neg j)).obj M) ≫ (B.G (neg j)).map (B.counitApp j M) = 𝟙 _) :
    B.unitApp j ((A.G (pos i)).obj ((B.G (neg j)).obj M)) ≫
        (B.G (neg j)).map (K.back i j ((B.G (neg j)).obj M)) ≫
          (B.G (neg j)).map ((A.G (pos i)).map (B.counitApp j M)) =
      (K.iso (pos i) (neg j)).hom.app M := by
  have h : (A.G (pos i)).map ((B.G (neg j)).map (B.counitApp j M)) ≫
        (K.iso (pos i) (neg j)).hom.app M =
      (K.iso (pos i) (neg j)).hom.app ((B.G (pos j)).obj ((B.G (neg j)).obj M)) ≫
        (B.G (neg j)).map ((A.G (pos i)).map (B.counitApp j M)) :=
    (K.iso (pos i) (neg j)).hom.naturality (B.counitApp j M)
  rw [← K.unit_right (pos i) j ((B.G (neg j)).obj M), Category.assoc, Category.assoc,
    ← Functor.map_comp_assoc (B.G (neg j)), back, Iso.hom_inv_id_app]
  simp only [Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← h, ← Functor.map_comp_assoc, hz]
  simp

/-- The mate of the crossing without factor is invertible. -/
theorem isIso_mate_crossings (i j : I) (M : D)
    (hz : B.unitApp j ((B.G (neg j)).obj M) ≫ (B.G (neg j)).map (B.counitApp j M) = 𝟙 _) :
    IsIso ((K.crossings Q hiso).mate i j M) := by
  rw [show (K.crossings Q hiso).mate i j M = (K.iso (pos i) (neg j)).hom.app M from
    K.unit_back_counit i j M hz]
  infer_instance

/-- The mate of the crossing with the factor is invertible if the factor in the mate of the dot
and the dot of the other strand is. -/
theorem isIso_symm_mate_crossings (i j : I) (M : D)
    (hp : ∀ N, (A.G (pos j)).map (A.unitApp j N) ≫ A.counitApp j ((A.G (pos j)).obj N) = 𝟙 _)
    (hz : A.unitApp j ((A.G (neg j)).obj M) ≫ (A.G (neg j)).map (A.counitApp j M) = 𝟙 _)
    (hne : j ≠ i → IsIso (KLR.evalPair (Q j i)
      (End.of (A.mateDot j ((B.G (pos i)).obj M)))
      (End.of ((A.G (neg j)).map ((B.dot i).app M))) : End _))
    (heq : j = i → IsIso (A.mateDot j ((B.G (pos i)).obj M) -
      (A.G (neg j)).map ((B.dot i).app M))) :
    IsIso ((K.crossings Q hiso).symm.mate i j M) := by
  set N := (A.G (neg j)).obj M
  set Y := (B.G (pos i)).obj N
  set P := K.past j i N ≫ (B.G (pos i)).map (A.counitApp j M)
  set e := A.unitApp j Y ≫ (A.G (neg j)).map P
  have he : IsIso e := by
    have h : e = (K.iso (neg j) (pos i)).inv.app M := by
      refine Eq.trans ?_ (K.symm.unit_back_counit i j M hz)
      simp only [e, P, Functor.map_comp]
      rfl
    rw [h]
    infer_instance
  have hv : ∀ n, (A.G (pos j)).map ((B.dotPow i n).app N) ≫ P = P ≫ (B.dotPow i n).app M := by
    intro n
    induction n with
    | zero => simp [dotPow_zero]
    | succ n ih =>
      rw [dotPow_succ_app, Functor.map_comp, Category.assoc, dotPow_succ_app]
      simp only [P, Category.assoc] at ih ⊢
      rw [reassoc_of% K.dot_right (pos j) i N, ← (B.dot i).naturality, reassoc_of% ih]
  have hmate : (K.crossings Q hiso).symm.mate i j M =
      A.unitApp j Y ≫ (A.G (neg j)).map (gaugeApp Q hiso j i N ≫ P) := by
    simp only [MixedCrossings.mate, ← Functor.map_comp, P]
    exact congrArg (fun x => A.unitApp j Y ≫ (A.G (neg j)).map x) (Category.assoc _ _ _)
  rw [hmate]
  by_cases h : j = i
  swap
  · set x := End.of (A.mateDot j ((B.G (pos i)).obj M))
    set y := End.of ((A.G (neg j)).map ((B.dot i).app M))
    suffices hval : A.unitApp j Y ≫ (A.G (neg j)).map (gaugeApp Q hiso j i N ≫ P) =
        e ≫ (KLR.evalPair (Q j i) x y : End _) by
      have := hne h
      rw [hval]
      infer_instance
    rw [gauge_app_of_ne hiso h, evalPair₂, Preadditive.sum_comp, Functor.map_sum,
      Preadditive.comp_sum]
    refine (Finset.sum_congr rfl fun m _ => ?_).trans (Preadditive.comp_sum _ _ _).symm
    rw [Linear.smul_comp, Functor.map_smul, Linear.comp_smul, Category.assoc,
      unit_map_dotPow (hp Y), hv, Functor.map_comp, ← map_dotPow_app B (A.G (neg j)) i (m 1)]
    refine Eq.trans ?_ (Linear.comp_smul _ _ _ _ _ _).symm
    refine congrArg _ ?_
    simp only [e, End.mul_def, Category.assoc]
    rfl
  subst h
  have : IsIso (A.mateDot j ((B.G (pos j)).obj M) - (A.G (neg j)).map ((B.dot j).app M)) :=
    heq rfl
  set δ := A.mateDot j ((B.G (pos j)).obj M) - (A.G (neg j)).map ((B.dot j).app M)
  set v := (A.G (pos j)).map ((B.dot j).app N)
  set r := stayApp hiso j N
  have hvr : r ≫ v = v ≫ r :=
    stayInv_intertwine hiso (𝟭 D) (𝟭 D) ((A.dot j).naturality _).symm rfl
  have hv₁ : v ≫ P = P ≫ (B.dot j).app M := by simpa [v, dotPow_succ, dotPow_zero] using hv 1
  have key : ∀ g, v ≫ g = g ≫ v →
      A.unitApp j Y ≫ (A.G (neg j)).map (dotSub A B j N ≫ g ≫ P) =
        (A.unitApp j Y ≫ (A.G (neg j)).map (g ≫ P)) ≫ δ := by
    intro g hg
    rw [dotSub, Preadditive.sub_comp, Functor.map_sub, Preadditive.comp_sub,
      unit_map_dot (hp Y), reassoc_of% hg, hv₁, Preadditive.comp_sub]
    simp only [Functor.map_comp, Category.assoc]
  have e₁ := key r hvr.symm
  have e₂ := key (r ≫ r) (by rw [Category.assoc, hvr, reassoc_of% hvr])
  rw [dotSub_stayInv_assoc] at e₁
  rw [Category.assoc, dotSub_stayInv_assoc] at e₂
  rw [gauge_app_self, Preadditive.neg_comp, Functor.map_neg, Preadditive.comp_neg,
    Category.assoc, (IsIso.eq_comp_inv δ).2 e₂.symm, (IsIso.eq_comp_inv δ).2 e₁.symm]
  have h : IsIso ((e ≫ inv δ) ≫ inv δ) := inferInstance
  exact ⟨⟨-inv ((e ≫ inv δ) ≫ inv δ), by simp [e], by simp [e]⟩⟩

end Interchange

end Canon.TwoKacMoody.Action

end
