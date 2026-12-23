/-
Leading exponents of the doubled values of reduced links from those of loop systems.
-/
import Canon.Lemmas.Skein.RogerYang.Independence.CoreLoop
import Canon.Lemmas.Skein.RogerYang.Independence.Main

/-!
# Leading exponents of doubled values

The square of the value of a reduced link, times the horocycle lengths at its ends, is a constant
times a product `∏ (ℓ_i + t_i)` over the curves of its doubled loop system.  Each term of the
expansion is the value of a subsystem, so the exponent of the whole system is the leading one.

## Main statements

* `Skein.RogerYang.exists_leading_of_doubled`: distinct leading exponents of doubled values.
* `Skein.RogerYang.mem_span_range_of_exponent`: values of loop systems are in the span.
-/

open scoped Manifold ContDiff
open Teichmuller Set Submodule

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] {U : Type*} [TopologicalSpace U] {ι : U → Sbar}
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
  {Exp : Type*} [AddCommMonoid Exp] [LinearOrder Exp] {S : Set Exp}
  {F : S → DecoratedSpace ι → ℂ} {κ : Set Sbar → Exp}

/-- Values of loop systems lie in the span of the functions with exponents. -/
theorem mem_span_range_of_exponent
    (hκ : ∀ (L : Link (range ι)ᶜ) (p : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ),
      L.IsCrossingless c Fin.elim0 → IsEssentialParam L c Fin.elim0 →
      (∀ i, 0 < κ (coreSet (c i))) ∧ ∃ e : S, (e : Exp) = ∑ i, κ (coreSet (c i)) ∧
        ∃ b : ℂ, b ≠ 0 ∧ (fun x : DecoratedSpace ι => classicalValue x c Fin.elim0) = b • F e)
    (L : Link (range ι)ᶜ) (p : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
    (h : L.IsCrossingless c Fin.elim0) (he : IsEssentialParam L c Fin.elim0) :
    (fun x : DecoratedSpace ι => classicalValue x c Fin.elim0) ∈ span ℂ (range F) := by
  obtain ⟨-, e, -, b, -, hb⟩ := hκ L p c h he
  rw [hb]
  exact smul_mem _ _ (subset_span (mem_range_self e))

variable [IsOrderedCancelAddMonoid Exp]

/-- **Leading exponents of doubled values.**  `κ` gives the exponents of loop systems additively,
`Dbl L γ` says that `γ` is a doubled loop system of the reduced link `L`, and the exponent of such
a system determines the class of the link among those with the same ends. -/
theorem exists_leading_of_doubled
    (hκ : ∀ (L : Link (range ι)ᶜ) (p : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ),
      L.IsCrossingless c Fin.elim0 → IsEssentialParam L c Fin.elim0 →
      (∀ i, 0 < κ (coreSet (c i))) ∧ ∃ e : S, (e : Exp) = ∑ i, κ (coreSet (c i)) ∧
        ∃ b : ℂ, b ≠ 0 ∧ (fun x : DecoratedSpace ι => classicalValue x c Fin.elim0) = b • F e)
    (Dbl : Link (range ι)ᶜ → ∀ m : ℕ, (Fin m → ℝ → Sbar) → Prop)
    (hdata : ∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
      (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → IsEssentialParam L c a →
      Span.HasSimpleEnds a → ∃ (m : ℕ) (γ : Fin m → ℝ → Sbar) (t : Fin m → ℂ) (b : ℂ),
        Dbl L m γ ∧ b ≠ 0 ∧
        (∀ (r : ℕ) (sel : Fin r → Fin m), Function.Injective sel →
          ∃ (L₂ : Link (range ι)ᶜ) (d : Fin r → ℝ × ℝ → Sbar × ℝ),
            L₂.IsCrossingless d Fin.elim0 ∧ IsEssentialParam L₂ d Fin.elim0 ∧
            ∀ i s, (d i (s, 0)).1 = γ (sel i) s) ∧
        ∀ x : DecoratedSpace ι, classicalValue x c a * classicalValue x c a *
          ∏ e : Fin q × Bool, endLength x (Straighten.endPoint (a e.1) e.2) =
            b * ∏ i, (loopValue x (γ i) + t i))
    (hdet : ∀ (L L' : Link (range ι)ᶜ) (p q p' q' m m' : ℕ)
      (c : Fin p → ℝ × ℝ → Sbar × ℝ) (a : Fin q → ℝ × ℝ → Sbar × ℝ)
      (c' : Fin p' → ℝ × ℝ → Sbar × ℝ) (a' : Fin q' → ℝ × ℝ → Sbar × ℝ)
      (γ : Fin m → ℝ → Sbar) (γ' : Fin m' → ℝ → Sbar),
      L.IsCrossingless c a → IsEssentialParam L c a → Span.HasSimpleEnds a →
      L'.IsCrossingless c' a' → IsEssentialParam L' c' a' → Span.HasSimpleEnds a' →
      (range fun e : Fin q × Bool => Straighten.endPoint (a e.1) e.2) =
        (range fun e : Fin q' × Bool => Straighten.endPoint (a' e.1) e.2) →
      Dbl L m γ → Dbl L' m' γ' → ∑ i, κ (range (γ i)) = ∑ i, κ (range (γ' i)) →
      LinkClass.mk L = LinkClass.mk L') :
    ∀ (N : ℕ) (L : Fin N → Link (range ι)ᶜ) (p q : Fin N → ℕ)
      (c : ∀ i, Fin (p i) → ℝ × ℝ → Sbar × ℝ) (a : ∀ i, Fin (q i) → ℝ × ℝ → Sbar × ℝ),
      (∀ i, (L i).IsCrossingless (c i) (a i)) → (∀ i, IsEssentialParam (L i) (c i) (a i)) →
      (∀ i, Span.HasSimpleEnds (a i)) →
      (∀ i j, (range fun e : Fin (q i) × Bool => Straighten.endPoint (a i e.1) e.2) =
        range fun e : Fin (q j) × Bool => Straighten.endPoint (a j e.1) e.2) →
      Function.Injective (fun i => LinkClass.mk (L i)) →
      ∃ K : Fin N → S, Function.Injective K ∧ ∀ i, ∃ b : ℂ, b ≠ 0 ∧
        (fun x : DecoratedSpace ι => classicalValue x (c i) (a i) * classicalValue x (c i) (a i) *
            ∏ e : Fin (q i) × Bool, endLength x (Straighten.endPoint (a i e.1) e.2)) -
          b • F (K i) ∈ span ℂ (F '' {t | (t : Exp) < (K i : Exp)}) := by
  classical
  intro N L p q c a hL he ha hends hinj
  choose m γ t b hD hb hsub hval using fun i => hdata (L i) _ _ _ _ (hL i) (he i) (ha i)
  -- every subfamily has an exponent, the sum, and a value
  have hT : ∀ i (T : Finset (Fin (m i))), (∀ j ∈ T, 0 < κ (range (γ i j))) ∧
      ∃ e : S, (e : Exp) = ∑ j ∈ T, κ (range (γ i j)) ∧ ∃ β : ℂ, β ≠ 0 ∧
        (fun x : DecoratedSpace ι => ∏ j ∈ T, loopValue x (γ i j)) = β • F e := by
    intro i T
    have hsel : Function.Injective fun j => ((T.equivFin.symm j : T) : Fin (m i)) :=
      Subtype.val_injective.comp T.equivFin.symm.injective
    obtain ⟨L₂, d, hd, hde, hγ⟩ := hsub i T.card _ hsel
    have hcore : ∀ j, coreSet (d j) = range (γ i (T.equivFin.symm j : T)) := fun j =>
      congrArg range (funext fun s => hγ j s)
    have hloop : ∀ (x : DecoratedSpace ι) j, loopValue x (fun s => (d j (s, 0)).1) =
        loopValue x (γ i (T.equivFin.symm j : T)) :=
      fun x j => congrArg (loopValue x) (funext fun s => hγ j s)
    obtain ⟨hpos, e, he', β, hβ, hv⟩ := hκ L₂ _ d hd hde
    refine ⟨fun j hj => ?_, e, ?_, β, hβ, ?_⟩
    · have h1 := hpos (T.equivFin ⟨j, hj⟩)
      rwa [hcore, Equiv.symm_apply_apply] at h1
    · rw [he', ← Finset.sum_coe_sort T, ← T.equivFin.symm.sum_comp]
      exact Finset.sum_congr rfl fun j _ => by rw [hcore]
    · rw [← hv]
      funext x
      simp only [classicalValue, Finset.univ_eq_empty, Finset.prod_empty, mul_one, hloop]
      rw [← Finset.prod_coe_sort T, ← T.equivFin.symm.prod_comp]
  choose hpos K hK β hβ hprod using fun i => hT i Finset.univ
  refine ⟨K, fun i j hij => hinj ?_, fun i => ⟨b i * β i, mul_ne_zero (hb i) (hβ i), ?_⟩⟩
  · exact hdet _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hL i) (he i) (ha i) (hL j) (he j) (ha j)
      (hends i j) (hD i) (hD j) ((hK i).symm.trans ((congrArg Subtype.val hij).trans (hK j)))
  rw [show (fun x : DecoratedSpace ι => classicalValue x (c i) (a i) *
      classicalValue x (c i) (a i) *
      ∏ e : Fin (q i) × Bool, endLength x (Straighten.endPoint (a i e.1) e.2)) -
      (b i * β i) • F (K i) = ∑ T ∈ (Finset.univ : Finset (Fin (m i))).powerset.erase Finset.univ,
        (b i * ∏ j ∈ Finset.univ \ T, t i j) • fun x => ∏ j ∈ T, loopValue x (γ i j) from
    funext fun x => by
      have hfull : (b i * β i) * F (K i) x = b i * ∏ j, loopValue x (γ i j) := by
        rw [mul_assoc]
        exact congrArg (b i * ·) (congr_fun (hprod i) x).symm
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hfull, hval i x, Finset.prod_add,
        ← Finset.add_sum_erase _ _ (Finset.mem_powerset.2 (Finset.Subset.refl Finset.univ)),
        Finset.sum_apply, mul_add, Finset.mul_sum, _root_.sdiff_self, Finset.bot_eq_empty,
        Finset.prod_empty, mul_one, add_sub_cancel_left]
      exact Finset.sum_congr rfl fun T _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring]
  refine Submodule.sum_mem _ fun T hTm => smul_mem _ _ ?_
  obtain ⟨-, e, he', β', -, hv⟩ := hT i T
  rw [hv]
  refine smul_mem _ _ (subset_span (mem_image_of_mem F (Set.mem_ofPred.2 ?_)))
  obtain ⟨j, -, hj⟩ := Finset.exists_of_ssubset
    (Finset.ssubset_univ_iff.2 (Finset.ne_of_mem_erase hTm))
  rw [he', hK i]
  exact Finset.sum_lt_sum_of_subset (Finset.subset_univ T) (Finset.mem_univ j) hj
    (hpos i j (Finset.mem_univ j)) fun k _ _ => (hpos i k (Finset.mem_univ k)).le

end Skein.RogerYang
