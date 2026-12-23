/-
Extensions of a structure sheaf without pushforward.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientCyclic
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PushforwardTwoMembers

/-!
# Extensions of a structure sheaf without pushforward

On two charts let `0 → L → M → O → 0` be exact, with `O` the structure sheaf of a closed
subscheme, and lift the unit of `O` to either chart.  If the functions agreeing on both charts come
from the base, all functions on both are differences, and `L` on both charts is, uniquely, the
multiples by functions of the base of the difference of the lifts and the differences of the
sections on the charts, then the sections of `M` on both charts are the differences of sections on
the charts, each in one way.  So `M` has no derived pushforward.

## Main results

* `GradedRingDiagram.Subquotient.smul_tot_restrictTo_eq_zero`: the ideal kills a restriction.
* `GradedRingDiagram.Subquotient.IsCyclicBy.totEquiv_totRes`: values under restriction.
* `GradedRingDiagram.bijective_pairDifference_of_extension`: the criterion.
-/

open CategoryTheory TensorProduct Matrix DirectSum

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

namespace Subquotient

open _root_.AlgebraicGeometry.GradedRingDiagram.Subquotient

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} {κ : Type}

/-- **The functions of the ideal kill a subquotient restricted to it.** -/
theorem smul_tot_restrictTo_eq_zero (S : X.Subquotient κ) {I : ∀ U, Ideal (X.ring U)}
    {hI : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ I U, X.res h x ∈ I V} {U : P} (hc : HasComponents (I U))
    {b : X.ring U} (hb : b ∈ I U) (x : Tot (S.restrictTo I hI).toModule U) : b • x = 0 := by
  induction x using DirectSum.induction_on with
  | zero => exact smul_zero b
  | add y z hy hz => rw [smul_add, hy, hz, add_zero]
  | of k x =>
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine DirectSum.ext_component ℂ fun e => (smul_totOf_apply b k e _).trans ?_
    refine (Submodule.Quotient.mk_eq_zero
      ((S.restrictTo I hI).weightZero (⟨U, e⟩ : X.Site))).2 ?_
    show Subquotient.act (homComponent le_rfl k e b : (⟨U, k⟩ : X.Site) ⟶ ⟨U, e⟩) v.1 ∈
      (S.restrictTo I hI).den U
    rw [act_of_le (A := (⟨U, k⟩ : X.Site)) (B := (⟨U, e⟩ : X.Site)) _ le_rfl]
    refine Submodule.mem_sup_right (Submodule.smul_mem_smul (hc b hb (e - k)) ?_)
    exact S.res_num le_rfl v.1 v.2.1

variable [Fintype κ] {S : X.Subquotient κ} {U V : P} {g φ : κ → X.ring U} {η : ℤ}
  {I : Ideal (X.ring U)} {g' φ' : κ → X.ring V} {η' : ℤ} {I' : Ideal (X.ring V)}

/-- **Restriction in the values of two generators.** -/
theorem IsCyclicBy.totEquiv_totRes (h : S.IsCyclicBy U g φ η I)
    (h' : S.IsCyclicBy V g' φ' η' I') (hUV : U ≤ V) (hII : ∀ x ∈ I, X.res hUV x ∈ I')
    (z : Tot S.toModule U) {r : X.ring U} (hr : h.totEquiv z = Ideal.Quotient.mk I r) :
    h'.totEquiv (totRes S.toModule hUV z) =
      Ideal.Quotient.mk I' (X.res hUV r * (φ' ⬝ᵥ (X.res hUV ∘ g))) := by
  obtain ⟨r', hr', he⟩ : ∃ r', h.totEquiv z = Ideal.Quotient.mk I r' ∧
      h'.totEquiv (totRes S.toModule hUV z) =
        Ideal.Quotient.mk I' (X.res hUV r' * (φ' ⬝ᵥ (X.res hUV ∘ g))) := by
    clear hr
    induction z using DirectSum.induction_on with
    | zero => exact ⟨0, by rw [map_zero, map_zero],
        (congrArg _ (map_zero (totRes S.toModule hUV))).trans (by simp)⟩
    | add y y' hy hy' =>
      obtain ⟨a, ha, ha'⟩ := hy
      obtain ⟨b, hb, hb'⟩ := hy'
      exact ⟨a + b, by rw [map_add, ha, hb, map_add],
        by rw [map_add, map_add, ha', hb', ← map_add, ← add_mul, ← map_add]⟩
    | of k x =>
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      refine ⟨φ ⬝ᵥ v.1, h.totEquiv_totOf k v, ?_⟩
      have e : totRes S.toModule hUV (totOf S.toModule U k (Submodule.Quotient.mk v)) =
          totOf S.toModule V k (Submodule.Quotient.mk
            ⟨Subquotient.act (homComponent hUV k k 1) v.1, S.act_mem _ v.2⟩) :=
              DirectSum.toModule_lof _ _ _
      refine (congrArg h'.totEquiv e).trans ((h'.totEquiv_totOf k _).trans
        (Ideal.Quotient.eq.2 ?_))
      show φ' ⬝ᵥ Subquotient.act (homComponent hUV k k 1) v.1 - _ ∈ I'
      rw [act_of_le (A := (⟨U, k⟩ : X.Site)) (B := (⟨V, k⟩ : X.Site)) _ hUV,
        homComponent_coe hUV (by rw [sub_self]; exact one_mem_piece V), one_smul]
      have := h'.dot_den _ (S.res_den hUV _ (h.sub_mem v.1 v.2.1))
      rw [show X.res hUV ∘ (v.1 - (φ ⬝ᵥ v.1) • g) =
          X.res hUV ∘ v.1 - X.res hUV (φ ⬝ᵥ v.1) • (X.res hUV ∘ g) from
        funext fun _ => (map_sub _ _ _).trans (congrArg _ (map_mul _ _ _)),
        dotProduct_sub, dotProduct_smul, smul_eq_mul] at this
      exact this
  rw [he, Ideal.Quotient.eq, ← sub_mul, ← map_sub]
  exact Ideal.mul_mem_right _ _ (hII _ (Ideal.Quotient.eq.1 (hr'.symm.trans hr)))

end Subquotient

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}
  {f : Fin 2 → ι} {V : Q} {J : ∀ U, Ideal ((X.prod Y).ring U)}
  {hJ : ∀ {U U' : {s : Finset ι // s.Nonempty} × Q} (h : U ≤ U'), ∀ x ∈ J U,
    (X.prod Y).res h x ∈ J U'}

/-- The difference of the restrictions to both charts, in values. -/
theorem valueAt_pairDifference (M : (X.prod Y).Modules)
    (x : ((twoSystem (X := X) (Y := Y) f V).obj M).obj {0} ×
      ((twoSystem (X := X) (Y := Y) f V).obj M).obj {1})
    (hS : (({0, 1} : Finset (Fin 2)).image f).Nonempty) :
    valueAt (pos := chartPos) (FinsetComplex.pairDifference
        ((twoSystem (X := X) (Y := Y) f V).obj M) 0 1 x) hS =
      totRes M (le_twoOpen_right f V) (valueAt (pos := chartPos) x.2
          ((Finset.singleton_nonempty _).image f)) -
        totRes M (le_twoOpen_left f V) (valueAt (pos := chartPos) x.1
          ((Finset.singleton_nonempty _).image f)) :=
  congrArg₂ (· - ·)
    (cechTrans_apply chartPos (fun hS h => chartPos_mono hS h) V M
      (Finset.image_subset_image (by simp)) ((Finset.singleton_nonempty _).image f) hS x.2)
    (cechTrans_apply chartPos (fun hS h => chartPos_mono hS h) V M
      (Finset.image_subset_image (by simp)) ((Finset.singleton_nonempty _).image f) hS x.1)

/-- The difference of the restrictions to both charts is injective when it is so on sections. -/
theorem injective_pairDifference_of_tot (M : (X.prod Y).Modules)
    (hinj : ∀ x₀ x₁, totRes M (le_twoOpen_right f V) x₁ - totRes M (le_twoOpen_left f V) x₀ = 0 →
      x₀ = 0 ∧ x₁ = 0) :
    Function.Injective
      (FinsetComplex.pairDifference ((twoSystem (X := X) (Y := Y) f V).obj M) 0 1) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hne := (Finset.insert_nonempty (0 : Fin 2) {1}).image f
  obtain ⟨h₀, h₁⟩ := hinj _ _ ((valueAt_pairDifference M x hne).symm.trans
    (congrArg (fun z => valueAt (pos := chartPos) z hne) hx))
  exact Prod.ext (valueAt_ext fun _ => h₀) (valueAt_ext fun _ => h₁)

/-- The difference of the restrictions to both charts is surjective when it is so on sections. -/
theorem surjective_pairDifference_of_tot (M : (X.prod Y).Modules)
    (hsurj : ∀ y, ∃ x₀ x₁,
      totRes M (le_twoOpen_right f V) x₁ - totRes M (le_twoOpen_left f V) x₀ = y) :
    Function.Surjective
      (FinsetComplex.pairDifference ((twoSystem (X := X) (Y := Y) f V).obj M) 0 1) := fun y => by
  obtain ⟨x₀, x₁, h⟩ :=
    hsurj (valueAt (pos := chartPos) y ((Finset.insert_nonempty (0 : Fin 2) {1}).image f))
  exact ⟨(fun _ => x₀, fun _ => x₁),
    valueAt_ext fun hS => (valueAt_pairDifference M _ hS).trans h⟩

variable {hJ₀ : ∀ U, ∀ x ∈ J U, ∀ d, ((X.prod Y).coaction U x).coeff d ∈ J U}

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- Multiples by functions of the base restrict. -/
theorem totRes_sndRing_smul (M : (X.prod Y).Modules) {U U' : {s : Finset ι // s.Nonempty}}
    (h : ((U, V) : _ × Q) ≤ (U', V)) (b : Y.ring V) (x : Tot M (U, V)) :
    totRes M h (sndRing X Y V U b • x) = sndRing X Y V U' b • totRes M h x := by
  rw [LinearMap.map_smulₛₗ]
  exact congrArg (· • totRes M h x) (res_sndRing_fst V h b)

/-- **Criterion**: an extension `M` of the structure sheaf by `L` whose sections on both charts
are the differences of sections on the charts, each in one way. -/
theorem bijective_pairDifference_of_extension {L M : (X.prod Y).Modules} (u : L ⟶ M)
    (p : M ⟶ structureSheaf J hJ)
    (hu : Function.Injective (totMap (twoOpen f V {0, 1}) u))
    (hex : ∀ t, Function.Exact (totMap (twoOpen f V t) u) (totMap (twoOpen f V t) p))
    (hkill : ∀ U, ∀ b ∈ J U, ∀ x : Tot M U, b • x = 0)
    (s₀ : Tot M (twoOpen f V {0})) (s₁ : Tot M (twoOpen f V {1}))
    (hs₀ : totStructureEquiv J hJ _ hJ₀ (totMap _ p s₀) = 1)
    (hs₁ : totStructureEquiv J hJ _ hJ₀ (totMap _ p s₁) = 1)
    (z : Tot L (twoOpen f V {0, 1}))
    (hz : totMap _ u z =
      totRes M (le_twoOpen_right f V) s₁ - totRes M (le_twoOpen_left f V) s₀)
    (E₀ : Tot L (twoOpen f V {0}) ≃ₗ[(X.prod Y).ring (twoOpen f V {0})]
      (X.prod Y).ring (twoOpen f V {0}) ⧸ J (twoOpen f V {0}))
    (E₁ : Tot L (twoOpen f V {1}) ≃ₗ[(X.prod Y).ring (twoOpen f V {1})]
      (X.prod Y).ring (twoOpen f V {1}) ⧸ J (twoOpen f V {1}))
    (E : Tot L (twoOpen f V {0, 1}) ≃ₗ[(X.prod Y).ring (twoOpen f V {0, 1})]
      (X.prod Y).ring (twoOpen f V {0, 1}) ⧸ J (twoOpen f V {0, 1}))
    {δ l : (X.prod Y).ring (twoOpen f V {0, 1})}
    (hδ : E z = Ideal.Quotient.mk _ δ)
    (hE₀ : ∀ x a, E₀ x = Ideal.Quotient.mk _ a →
      E (totRes L (le_twoOpen_left f V) x) =
        Ideal.Quotient.mk _ ((X.prod Y).res (le_twoOpen_left f V) a))
    (hE₁ : ∀ x a, E₁ x = Ideal.Quotient.mk _ a →
      E (totRes L (le_twoOpen_right f V) x) =
        Ideal.Quotient.mk _ ((X.prod Y).res (le_twoOpen_right f V) a * l))
    (hdiff : ∀ y, ∃ a c, y -
        ((X.prod Y).res (le_twoOpen_right f V) c - (X.prod Y).res (le_twoOpen_left f V) a) ∈
      J (twoOpen f V {0, 1}))
    (hagree : ∀ a c, (X.prod Y).res (le_twoOpen_left f V) a -
          (X.prod Y).res (le_twoOpen_right f V) c ∈ J (twoOpen f V {0, 1}) →
        ∃ b, a - sndRing X Y V _ b ∈ J (twoOpen f V {0}) ∧
          c - sndRing X Y V _ b ∈ J (twoOpen f V {1}))
    (hsurj : ∀ y, ∃ b a c, y - (sndRing X Y V _ b * δ +
        ((X.prod Y).res (le_twoOpen_right f V) c * l -
          (X.prod Y).res (le_twoOpen_left f V) a)) ∈ J (twoOpen f V {0, 1}))
    (hzero : ∀ b a c, sndRing X Y V _ b * δ +
        ((X.prod Y).res (le_twoOpen_right f V) c * l -
          (X.prod Y).res (le_twoOpen_left f V) a) ∈ J (twoOpen f V {0, 1}) →
        (sndRing X Y V _ b ∈ J (twoOpen f V {0}) ∧ sndRing X Y V _ b ∈ J (twoOpen f V {1})) ∧
          a ∈ J (twoOpen f V {0}) ∧ c ∈ J (twoOpen f V {1})) :
    Function.Bijective
      (FinsetComplex.pairDifference ((twoSystem (X := X) (Y := Y) f V).obj M) 0 1) := by
  let O := structureSheaf J hJ
  let e (t : Finset (Fin 2)) := totStructureEquiv J hJ (twoOpen f V t) hJ₀
  have he {U U'} (h : U ≤ U') (y : Tot O U) {a} (ha : totStructureEquiv J hJ U hJ₀ y =
      Ideal.Quotient.mk _ a) : totStructureEquiv J hJ U' hJ₀ (totRes O h y) =
      Ideal.Quotient.mk _ ((X.prod Y).res h a) := by
    rw [(LinearEquiv.eq_symm_apply _).2 ha]
    exact totStructureEquiv_totRes J hJ hJ₀ h a
  have hp {t t'} (h : twoOpen f V t ≤ twoOpen f V t') (x : Tot M (twoOpen f V t)) {a}
      (ha : e t (totMap _ p x) = Ideal.Quotient.mk _ a) :
      e t' (totMap _ p (totRes M h x)) = Ideal.Quotient.mk _ ((X.prod Y).res h a) :=
    (congrArg (e t') (totRes_totMap h p x)).trans (he h _ ha)
  refine ⟨injective_pairDifference_of_tot M fun x₀ x₁ hx => ?_,
    surjective_pairDifference_of_tot M fun y => ?_⟩
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e {0} (totMap _ p x₀))
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (e {1} (totMap _ p x₁))
    obtain ⟨b, hb₀, hb₁⟩ := hagree a c (by
      refine Ideal.Quotient.eq.1 ?_
      rw [← hp (le_twoOpen_left f V) x₀ ha.symm, ← hp (le_twoOpen_right f V) x₁ hc.symm,
        sub_eq_zero.1 hx])
    have hker {k : Fin 2} (x : Tot M (twoOpen f V {k})) (s : Tot M (twoOpen f V {k})) {a'}
        (hs : e {k} (totMap _ p s) = 1) (ha' : e {k} (totMap _ p x) = Ideal.Quotient.mk _ a')
        (hb : a' - sndRing X Y V (chartPos (({k} : Finset (Fin 2)).image f)) b ∈
          J (twoOpen f V {k})) :
        ∃ m, totMap _ u m =
          x - sndRing X Y V (chartPos (({k} : Finset (Fin 2)).image f)) b • s := by
      refine (hex {k} _).1 ((e {k}).injective ?_)
      rw [map_sub, map_sub, map_smul, map_smul, hs, ha', map_zero, Algebra.smul_def, mul_one]
      exact (map_sub (Ideal.Quotient.mk (J (twoOpen f V {k}))) _ _).symm.trans
        (Ideal.Quotient.eq_zero_iff_mem.2 hb)
    obtain ⟨m₀, hm₀⟩ := hker x₀ s₀ hs₀ ha.symm hb₀
    obtain ⟨m₁, hm₁⟩ := hker x₁ s₁ hs₁ hc.symm hb₁
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (E₀ m₀)
    obtain ⟨c', hc'⟩ := Ideal.Quotient.mk_surjective (E₁ m₁)
    have hw : sndRing X Y V (chartPos (({0, 1} : Finset (Fin 2)).image f)) b • z +
        (totRes L (le_twoOpen_right f V) m₁ - totRes L (le_twoOpen_left f V) m₀) = 0 := by
      refine hu ?_
      rw [map_add, map_smul, hz, map_sub, totRes_totMap, totRes_totMap, hm₁, hm₀, map_sub,
        map_sub, totRes_sndRing_smul, totRes_sndRing_smul, map_zero, smul_sub]
      refine Eq.trans ?_ hx
      abel
    obtain ⟨⟨hb0, hb1⟩, ha0, hc0⟩ := hzero b a' c' (by
      refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
      have h := congrArg E hw
      rw [map_add, map_smul, hδ, map_sub, hE₁ m₁ c' hc'.symm, hE₀ m₀ a' ha'.symm, map_zero] at h
      exact h)
    have hm0 : m₀ = 0 := E₀.injective (by
      rw [map_zero, ← ha', Ideal.Quotient.eq_zero_iff_mem]
      exact ha0)
    have hm1 : m₁ = 0 := E₁.injective (by
      rw [map_zero, ← hc', Ideal.Quotient.eq_zero_iff_mem]
      exact hc0)
    rw [hm0, map_zero, hkill _ _ hb0, sub_zero] at hm₀
    rw [hm1, map_zero, hkill _ _ hb1, sub_zero] at hm₁
    exact ⟨hm₀.symm, hm₁.symm⟩
  · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (e {0, 1} (totMap _ p y))
    obtain ⟨a, c, hac⟩ := hdiff r
    have hps {k : Fin 2} (s : Tot M (twoOpen f V {k})) (a : (X.prod Y).ring (twoOpen f V {k}))
        (hs : e {k} (totMap _ p s) = 1) :
        e {k} (totMap _ p (a • s)) = Ideal.Quotient.mk _ a := by
      rw [map_smul, map_smul, hs, Algebra.smul_def, mul_one]
      rfl
    obtain ⟨m, hm⟩ := (hex {0, 1} (y - (totRes M (le_twoOpen_right f V) (c • s₁) -
        totRes M (le_twoOpen_left f V) (a • s₀)))).1 <| (e {0, 1}).injective <| by
      rw [map_sub, map_sub, map_sub, map_sub, hp (le_twoOpen_right f V) _ (hps s₁ c hs₁),
        hp (le_twoOpen_left f V) _ (hps s₀ a hs₀), map_zero, ← hr]
      exact (congrArg (_ - ·) (map_sub _ _ _).symm).trans
        ((map_sub _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 hac))
    obtain ⟨r', hr'⟩ := Ideal.Quotient.mk_surjective (E m)
    obtain ⟨b, a', c', hbac⟩ := hsurj r'
    have hme : m = sndRing X Y V (chartPos (({0, 1} : Finset (Fin 2)).image f)) b • z +
        (totRes L (le_twoOpen_right f V) (E₁.symm (Ideal.Quotient.mk _ c')) -
          totRes L (le_twoOpen_left f V) (E₀.symm (Ideal.Quotient.mk _ a'))) := by
      refine E.injective ?_
      rw [map_add, map_smul, hδ, map_sub, hE₁ _ c' (E₁.apply_symm_apply _),
        hE₀ _ a' (E₀.apply_symm_apply _), ← hr']
      exact (Ideal.Quotient.eq.2 hbac).trans (by
        rw [map_add, map_mul, map_sub]
        rfl)
    refine ⟨a • s₀ + (sndRing X Y V (chartPos (({0} : Finset (Fin 2)).image f)) b • s₀ +
        totMap _ u (E₀.symm (Ideal.Quotient.mk _ a'))),
      c • s₁ + (sndRing X Y V (chartPos (({1} : Finset (Fin 2)).image f)) b • s₁ +
        totMap _ u (E₁.symm (Ideal.Quotient.mk _ c'))), ?_⟩
    rw [hme, map_add, map_smul, hz, map_sub, totRes_totMap, totRes_totMap, smul_sub,
      ← totRes_sndRing_smul M (le_twoOpen_right f V),
      ← totRes_sndRing_smul M (le_twoOpen_left f V)] at hm
    rw [← sub_add_cancel y (totRes M (le_twoOpen_right f V) (c • s₁) -
        totRes M (le_twoOpen_left f V) (a • s₀)), ← hm]
    simp only [map_add]
    abel

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
