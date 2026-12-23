import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.Lemmas.SSet.HomSpaceNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Simplicial sets of families over extended simplices

A class of families `P → |Δ^l|_e → V` of maps that is closed under pullback along the maps of
extended simplices forms a simplicial set.  It is trivially fibrant as soon as it has a vertex
and a family on the boundary hyperplanes, good on each of them, extends to a good family.

## Main results

* `StableMappingClass.Classifying.FamilyClass.trivialFibrations_toUnit`: the criterion.
-/

open CategoryTheory CartesianMonoidalCategory Simplicial Opposite HigherBord

noncomputable section

namespace StableMappingClass.Classifying

/-- A class of families of maps `P → V` over extended simplices, closed under pullback. -/
structure FamilyClass (P V : Type) where
  /-- The families of the class. -/
  good : ∀ l, (P → ExtSimplex l → V) → Prop
  /-- The class is closed under pullback. -/
  good_map : ∀ {m l : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (g : P → ExtSimplex l → V),
    good l g → good m fun p s => g p (ExtSimplex.map f s)

namespace FamilyClass

variable {P V : Type} (K : FamilyClass P V)

/-- The simplicial set of the families of a class. -/
def toSSet : SSet.{0} where
  obj d := {g : P → ExtSimplex d.unop.len → V // K.good d.unop.len g}
  map θ := ↾fun g => ⟨fun p s => g.1 p (ExtSimplex.map θ.unop.toOrderHom s),
    K.good_map _ g.1 g.2⟩
  map_id d := by
    ext g p s
    exact congrArg (g.1 p) (ExtSimplex.map_id s)
  map_comp {d d' d''} θ θ' := by
    ext g p s
    exact congrArg (g.1 p)
      (ExtSimplex.map_comp (⇑θ'.unop.toOrderHom) (⇑θ.unop.toOrderHom) s)

/-- **The criterion for contractibility:** a class with a vertex, in which families given on all
boundary hyperplanes extend, is trivially fibrant. -/
theorem trivialFibrations_toUnit (h₀ : ∃ g, K.good 0 g)
    (hext : ∀ (l : ℕ) (g : P → ExtSimplex (l + 1) → V),
      (∀ j : Fin (l + 2), K.good l fun p s => g p (ExtSimplex.map j.succAbove s)) →
      ∃ G, K.good (l + 1) G ∧ ∀ (j : Fin (l + 2)) p s, s.1 j = 0 → G p s = g p s) :
    SSet.trivialFibrations (toUnit K.toSSet) := by
  classical
  rw [SSet.trivialFibrations_toUnit_iff_boundary]
  intro n f
  obtain ⟨v₀, hv₀⟩ := h₀
  obtain _ | l := n
  · let v : K.toSSet _⦋0⦌ := ⟨v₀, hv₀⟩
    refine ⟨SSet.yonedaEquiv.symm v, ?_⟩
    refine NatTrans.ext (funext fun c => ?_)
    ext s
    have hs := s.2
    simp only [SSet.boundary_zero] at hs
    exact hs.elim
  let σ : Fin (l + 2) → K.toSSet _⦋l⦌ := fun j => SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)
  have key : ∀ (j k : Fin (l + 2)) (p : P) (y : ExtSimplex (l + 1)), j < k →
      y.1 j = 0 → y.1 k = 0 →
      (σ j).1 p (ExtSimplex.faceProj j y) = (σ k).1 p (ExtSimplex.faceProj k y) := by
    intro j k p y hjk hyj hyk
    obtain _ | n := l
    · exfalso
      obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 1 := by
        constructor <;> ext <;> simp only [Fin.lt_def, Fin.val_zero, Fin.val_one] at * <;> omega
      have h := y.2
      rw [Fin.sum_univ_two, hyj, hyk] at h
      norm_num at h
    · have hι : SSet.stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ SSet.boundary.ι.{0} j =
          SSet.stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ SSet.boundary.ι.{0} k := by
        rw [← cancel_mono (∂Δ[n + 1 + 1] : (Δ[n + 1 + 1] : SSet.{0}).Subcomplex).ι,
          Category.assoc, Category.assoc, SSet.boundary.ι_ι, SSet.boundary.ι_ι]
        have h := SimplexCategory.δ_comp_δ' (n := n) (i := j.castPred (Fin.ne_last_of_lt hjk))
          (j := k) (by simpa using hjk)
        exact ((SSet.stdSimplex.{0}.map_comp _ _).symm.trans
          ((congrArg (SSet.stdSimplex.{0}.map) h.symm).trans (SSet.stdSimplex.{0}.map_comp _ _)))
      have hc := congrArg SSet.yonedaEquiv (congrArg (fun φ => φ ≫ f) hι)
      simp only [Category.assoc] at hc
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at hc
      have hu := ExtSimplex.map_faceProj j y hyj
      have hu0 : (ExtSimplex.faceProj j y).1 (k.pred (Fin.ne_zero_of_lt hjk)) = 0 := by
        have := ExtSimplex.map_succAbove_val_succAbove j (ExtSimplex.faceProj j y)
          (k.pred (Fin.ne_zero_of_lt hjk))
        rw [hu, Fin.succAbove_pred_of_lt j k hjk] at this
        rw [← this, hyk]
      have hw := ExtSimplex.map_faceProj _ _ hu0
      set w := ExtSimplex.faceProj (k.pred (Fin.ne_zero_of_lt hjk)) (ExtSimplex.faceProj j y)
      have hk' : ExtSimplex.faceProj k y =
          ExtSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove w := by
        rw [← ExtSimplex.faceProj_map k
          (ExtSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove w),
          HigherCat.map_succAbove_map_succAbove j k hjk w, hw, hu]
      rw [hk', ← hw]
      exact congrArg (fun τ : K.toSSet _⦋n⦌ => τ.1 p w) hc
  let g : P → ExtSimplex (l + 1) → V := fun p s =>
    if h : ∃ j, s.1 j = 0 then (σ h.choose).1 p (ExtSimplex.faceProj h.choose s)
    else v₀ p (ExtSimplex.map (fun _ => 0) s)
  have hg : ∀ (j : Fin (l + 2)) p z, g p (ExtSimplex.map j.succAbove z) = (σ j).1 p z := by
    intro j p z
    have hj := ExtSimplex.map_succAbove_val_self j z
    have h : ∃ i, (ExtSimplex.map j.succAbove z).1 i = 0 := ⟨j, hj⟩
    simp only [g, dif_pos h]
    rcases lt_trichotomy h.choose j with hlt | heq | hgt
    · rw [key _ _ p _ hlt h.choose_spec hj, ExtSimplex.faceProj_map]
    · rw [heq, ExtSimplex.faceProj_map]
    · rw [← key _ _ p _ hgt hj h.choose_spec, ExtSimplex.faceProj_map]
  obtain ⟨G, hG, hGg⟩ := hext l g fun j => by
    have e : (fun p s => g p (ExtSimplex.map j.succAbove s)) = (σ j).1 :=
      funext fun p => funext fun z => hg j p z
    rw [e]
    exact (σ j).2
  let τ : K.toSSet _⦋l + 1⦌ := ⟨G, hG⟩
  refine ⟨SSet.yonedaEquiv.symm τ, SSet.boundary.hom_ext fun j => ?_⟩
  apply SSet.yonedaEquiv.injective
  refine Eq.trans ?_ (rfl : σ j = SSet.yonedaEquiv (SSet.boundary.ι j ≫ f))
  rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp,
    Equiv.apply_symm_apply]
  refine Subtype.ext (funext fun p => funext fun z => ?_)
  exact (hGg j p _ (ExtSimplex.map_succAbove_val_self j z)).trans (hg j p z)

end FamilyClass

end StableMappingClass.Classifying
