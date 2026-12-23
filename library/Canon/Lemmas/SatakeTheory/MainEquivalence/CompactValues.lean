import Canon.Lemmas.CategoryTheory.Triangulated.CompactFactors
import Canon.Lemmas.SatakeTheory.MainEquivalence.VanishingTower
import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Values at compact objects

Let `c : C ⥤ D` be an exact functor with a fully faithful left adjoint and a right adjoint `r`, and
`E ⟶ 𝟭 C` a transformation that splits on the objects which `c` kills.  Then the maps from the value
of `c` at a compact object to `N` lift to `c (E (r N))` as soon as they are zero on one compact
object.  If `E` raises degrees, then the values of `c` at compact objects are bounded above, and
maps from them to coproducts of objects with one bound below factor through finitely many summands.

## Main results

* `SatakeTheory.MainEquivalence.exists_compact_forall_lift`: lifts of maps.
* `SatakeTheory.MainEquivalence.exists_forall_eq_zero`: the values are bounded above.
* `SatakeTheory.MainEquivalence.exists_comp_sigmaRestrict_eq`: maps to coproducts.
-/

universe w v v' u u'

noncomputable section

namespace SatakeTheory.MainEquivalence

open CategoryTheory Limits Pretriangulated Triangulated
open CategoryTheory.Triangulated.CompactThick

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCoproducts.{w} C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [HasCoproducts.{w} D] [LocallySmall.{w} D]
  {c : C ⥤ D} [c.CommShift ℤ] [c.IsTriangulated] {e r : D ⥤ C} (adj : e ⊣ c) [IsIso adj.unit]
  (adj' : c ⊣ r) {E : C ⥤ C} [E.CommShift ℤ] [E.IsTriangulated] [E.IsRightAdjoint]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) E] (ε : E ⟶ 𝟭 C)

/-- The value of `c` at `E (r N)`, for the right adjoint `r` of `c`, has a map to `N`. -/
abbrev liftMap (N : D) : c.obj (E.obj (r.obj N)) ⟶ N :=
  c.map (ε.app _) ≫ adj'.counit.app N

omit [IsTriangulated D] [LocallySmall.{w} D] [E.IsRightAdjoint] in
include adj in
/-- These maps are compatible with coproducts. -/
theorem exists_sigma_comp_liftMap (hc : ∀ Z, IsZero (c.obj Z) → IsZero (c.obj (E.obj Z)))
    {J : Type w} (N : J → D) :
    ∃ i : ∐ (fun j => c.obj (E.obj (r.obj (N j)))) ≅ c.obj (E.obj (r.obj (∐ N))),
      i.hom ≫ liftMap adj' ε (∐ N) = Limits.Sigma.map fun j => liftMap adj' ε (N j) := by
  have : PreservesColimitsOfSize.{w, w} c := adj'.leftAdjoint_preservesColimits
  have : IsIso adj'.counit := (Adjunction.Triple.mk adj adj').isIso_unit_iff_isIso_counit.1 ‹_›
  have : PreservesColimitsOfShape (Discrete J) (r ⋙ c) :=
    preservesColimitsOfShape_of_natIso (asIso adj'.counit).symm
  let u := sigmaComparison r N
  have hu (j : J) : Sigma.ι _ j ≫ u = r.map (Sigma.ι N j) := ι_comp_sigmaComparison r N j
  have h1 : IsIso (c.map u) := by
    have h2 : sigmaComparison c (fun j => r.obj (N j)) ≫ c.map u = sigmaComparison (r ⋙ c) N :=
      Sigma.hom_ext _ _ fun j => by
        rw [ι_comp_sigmaComparison_assoc, ← c.map_comp, hu]
        exact (ι_comp_sigmaComparison (r ⋙ c) N j).symm
    have : IsIso (sigmaComparison c (fun j => r.obj (N j)) ≫ c.map u) := h2 ▸ inferInstance
    exact IsIso.of_isIso_comp_left (sigmaComparison c fun j => r.obj (N j)) _
  obtain ⟨Z, q, δ, hZ⟩ := distinguished_cocone_triangle u
  have h2 : IsIso (c.map (E.map u)) := (Triangle.isZero₃_iff_isIso₁ _
    (c.map_distinguished _ (E.map_distinguished _ hZ))).1
      (hc Z ((Triangle.isZero₃_iff_isIso₁ _ (c.map_distinguished _ hZ)).2 h1))
  refine ⟨asIso (sigmaComparison (E ⋙ c) (fun j => r.obj (N j))) ≪≫ asIso (c.map (E.map u)),
    Sigma.hom_ext _ _ fun j => ?_⟩
  have h3 : Sigma.ι (fun j => c.obj (E.obj (r.obj (N j)))) j ≫
      sigmaComparison (E ⋙ c) (fun j => r.obj (N j)) =
        c.map (E.map (Sigma.ι (fun j => r.obj (N j)) j)) := ι_comp_sigmaComparison (E ⋙ c) _ j
  have h4 : c.map (r.map (Sigma.ι N j)) ≫ adj'.counit.app (∐ N) =
      adj'.counit.app (N j) ≫ Sigma.ι N j := adj'.counit.naturality _
  have h5 : E.map (r.map (Sigma.ι N j)) ≫ ε.app _ = ε.app _ ≫ r.map (Sigma.ι N j) :=
    ε.naturality _
  rw [Iso.trans_hom, asIso_hom, asIso_hom, Category.assoc, reassoc_of% h3, ← c.map_comp_assoc,
    ← E.map_comp, hu, liftMap, ← c.map_comp_assoc, h5, c.map_comp, Category.assoc, h4,
    Limits.Sigma.ι_map, Category.assoc]

variable (hε : ∀ Z, IsZero (c.obj Z) → ∃ s : Z ⟶ E.obj Z, s ≫ ε.app Z = 𝟙 Z)
  {ι : Type w} {K : ι → D} (hK : ∀ i, factorsFiniteSums.{w} D (K i))
  (hK' : ∀ X : D, (∀ i (n : ℤ) (f : (K i)⟦n⟧ ⟶ X), f = 0) → IsZero X) {A : C}
  (hA : factorsFiniteSums.{w} C A)

include adj hε hK hK' hA

/-- **Lifts.**  The maps from the value at a compact object that vanish on one compact object
lift. -/
theorem exists_compact_forall_lift :
    ∃ P, factorsFiniteSums.{w} D P ∧ ∃ p : P ⟶ c.obj A, ∀ N (f : c.obj A ⟶ N), p ≫ f = 0 →
      ∃ f', f' ≫ liftMap adj' ε N = f := by
  -- the left adjoint of `c` is exact, and takes compact objects to compact objects
  let _ := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have : PreservesColimitsOfSize.{w, w} c := adj'.leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{w, w} e := adj.leftAdjoint_preservesColimits
  have h1 : e.FullyFaithful := adj.fullyFaithfulLOfIsIsoUnit
  have := h1.full
  have h2 : IsIso adj'.counit := (Adjunction.Triple.mk adj adj').isIso_unit_iff_isIso_counit.1 ‹_›
  -- the maps that lift along `ε` are those that extend along `η`
  let adjE := Adjunction.ofIsRightAdjoint E
  let η : A ⟶ E.leftAdjoint.obj A := adjE.unit.app A ≫ ε.app _
  have h3 {G : C} (g : E.leftAdjoint.obj A ⟶ G) : adjE.homEquiv _ _ g ≫ ε.app G = η ≫ g := by
    rw [adjE.homEquiv_unit, Category.assoc, ε.naturality]
    simp [η]
  obtain ⟨A', φ, δ, hφ⟩ := distinguished_cocone_triangle₁ η
  have hA' : factorsFiniteSums.{w} C A' := (factorsFiniteSums.{w} C).ext_of_isTriangulatedClosed₁ _
    hφ hA (factorsFiniteSums_obj adjE hA)
  -- the fibre of `η` maps to the cone of the counit by zero
  obtain ⟨Z, q, δ', hq⟩ := distinguished_cocone_triangle (adj.counit.app A)
  have hZ : IsZero (c.obj Z) := by
    have h4 : c.map (adj.counit.app A) = inv (adj.unit.app (c.obj A)) :=
      IsIso.eq_inv_of_hom_inv_id (adj.right_triangle_components A)
    have h5 : IsIso (c.map (adj.counit.app A)) := h4 ▸ inferInstance
    exact (Triangle.isZero₃_iff_isIso₁ _ (c.map_distinguished _ hq)).2 h5
  obtain ⟨s, hs⟩ := hε Z hZ
  have h4 : φ ≫ q = 0 := by
    have h5 : q = η ≫ (adjE.homEquiv _ _).symm (q ≫ s) := by
      rw [← h3, Equiv.apply_symm_apply, Category.assoc, hs, Category.comp_id]
    rw [h5, ← Category.assoc]
    exact (congrArg (· ≫ _) (comp_distTriang_mor_zero₁₂ _ hφ)).trans zero_comp
  obtain ⟨ψ, hψ⟩ : ∃ ψ : A' ⟶ e.obj (c.obj A), φ = ψ ≫ adj.counit.app A :=
    Triangle.coyoneda_exact₂ _ hq φ h4
  obtain ⟨P, hP, g, p, hp⟩ := exists_factor_map (F := e) (fun X hX => factorsFiniteSums_obj adj hX)
    hK hK' hA' ψ
  refine ⟨P, hP, p, fun N f hf => ?_⟩
  obtain ⟨f', h5⟩ : ∃ f' : A ⟶ r.obj N, c.map f' ≫ adj'.counit.app N = f :=
    ⟨adj'.homEquiv _ _ f, (adj'.homEquiv_counit _ _ _).symm.trans
      ((adj'.homEquiv _ _).symm_apply_apply f)⟩
  have h6 : p ≫ c.map f' = 0 := by
    rw [← cancel_mono (adj'.counit.app N), Category.assoc, h5, hf, zero_comp]
  have h7 : φ ≫ f' = 0 := by
    have h8 : e.map (c.map f') ≫ adj.counit.app (r.obj N) = adj.counit.app A ≫ f' :=
      adj.counit.naturality f'
    rw [hψ, ← hp, Category.assoc, Category.assoc, ← h8, ← e.map_comp_assoc, h6, e.map_zero,
      zero_comp, comp_zero]
  obtain ⟨g', hg'⟩ : ∃ g', f' = η ≫ g' := Triangle.yoneda_exact₂ _ hφ _ h7
  refine ⟨c.map (adjE.homEquiv _ _ g'), ?_⟩
  rw [liftMap, ← c.map_comp_assoc, h3, ← hg', h5]

variable {S : ℤ → ObjectProperty D} (hS : ∀ m, S (m + 1) ≤ S m)
  (hP : ∀ P, factorsFiniteSums.{w} D P → ∃ b, ∀ N, S b N → ∀ f : P ⟶ N, f = 0)
  (hE : ∀ m N, S m N → S (m + 1) (c.obj (E.obj (r.obj N))))

include adj' hS hP hE

/-- **Values at compact objects are bounded above.** -/
theorem exists_forall_eq_zero [HasProductsOfShape ℕ D] :
    ∃ b, ∀ N, S b N → ∀ f : c.obj A ⟶ N, f = 0 := by
  obtain ⟨P, hP', p, hp⟩ := exists_compact_forall_lift adj adj' ε hε hK hK' hA
  obtain ⟨b, hb⟩ := hP P hP'
  have hS' : Antitone S := antitone_int_of_succ_le hS
  refine ⟨b, fun N hN f => ?_⟩
  let F (n : ℕ) : D := Nat.rec N (fun _ X => c.obj (E.obj (r.obj X))) n
  have hF (n : ℕ) : S (b + n) (F n) := by
    induction n with
    | zero => simpa [F] using hN
    | succ n ih =>
      have h := hE _ _ ih
      rwa [add_assoc, ← Nat.cast_succ] at h
  refine eq_zero_of_tower hK' (F := F) (fun n => liftMap adj' ε (F n)) (fun i m => ?_)
    (fun n g => hp _ g (hb _ (hS' (by lia) _ (hF n)) _)) f
  obtain ⟨b', hb'⟩ := hP ((K i)⟦m⟧) ((factorsFiniteSums.{w} D).le_shift m _ (hK i))
  exact ⟨(b' - b).toNat, fun n hn => hb' _ (hS' (by lia) _ (hF n))⟩

/-- **Maps from values at compact objects** to coproducts of objects with one bound below factor
through finitely many summands. -/
theorem exists_comp_sigmaRestrict_eq [HasProductsOfShape ℕ D]
    (hc : ∀ Z, IsZero (c.obj Z) → IsZero (c.obj (E.obj Z)))
    (hS' : ∀ (m) (J : Type w), (S m).IsClosedUnderColimitsOfShape (Discrete J)) (m : ℤ)
    {J : Type w} {N : J → D} (hN : ∀ j, S m (N j)) (f : c.obj A ⟶ ∐ N) :
    ∃ s : Finset J, f ≫ sigmaRestrict N s = f := by
  classical
  obtain ⟨P, hP', p, hp⟩ := exists_compact_forall_lift adj adj' ε hε hK hK' hA
  obtain ⟨b, hb⟩ := exists_forall_eq_zero adj adj' ε hε hK hK' hA hS hP hE
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b ≤ m + n := ⟨(b - m).toNat, by lia⟩
  induction n generalizing m N with
  | zero =>
    have := hS' m J
    exact ⟨∅, by rw [hb _ (antitone_int_of_succ_le hS (by simpa using hn) _
      ((S m).prop_colimit _ fun j => hN j.as)) f, zero_comp]⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := hP' N (p ≫ f)
    obtain ⟨g, hg⟩ := hp _ (f - f ≫ sigmaRestrict N s) (by
      rw [Preadditive.comp_sub, ← Category.assoc, hs, sub_self])
    obtain ⟨i, hi⟩ := exists_sigma_comp_liftMap adj adj' ε hc N
    obtain ⟨t, ht⟩ := ih (m + 1) (fun j => hE m _ (hN j)) (g ≫ i.inv) (by lia)
    have h1 : sigmaRestrict _ t ≫ Limits.Sigma.map (fun j => liftMap adj' ε (N j)) =
        Limits.Sigma.map (fun j => liftMap adj' ε (N j)) ≫ sigmaRestrict N t := by
      refine Sigma.hom_ext _ _ fun j => ?_
      rw [Limits.Sigma.ι_map_assoc]
      by_cases h : j ∈ t
      · rw [ι_sigmaRestrict_of_mem _ h, reassoc_of% ι_sigmaRestrict_of_mem _ h, Limits.Sigma.ι_map]
      · rw [ι_sigmaRestrict_of_notMem _ h, reassoc_of% ι_sigmaRestrict_of_notMem _ h, zero_comp,
          comp_zero]
    have h2 : (f - f ≫ sigmaRestrict N s) ≫ sigmaRestrict N t = f - f ≫ sigmaRestrict N s := by
      have h3 : g ≫ liftMap adj' ε (∐ N) =
          (g ≫ i.inv) ≫ Limits.Sigma.map fun j => liftMap adj' ε (N j) := by
        rw [← hi, Category.assoc, Iso.inv_hom_id_assoc]
      rw [← hg, h3, Category.assoc, ← h1, ← Category.assoc, ht]
    have h3 : sigmaRestrict N s ≫ sigmaRestrict N (s ∪ t) = sigmaRestrict N s :=
      Sigma.hom_ext _ _ fun j => by
        by_cases h : j ∈ s
        · rw [reassoc_of% ι_sigmaRestrict_of_mem N h, ι_sigmaRestrict_of_mem N h,
            ι_sigmaRestrict_of_mem N (Finset.mem_union_left t h)]
        · rw [reassoc_of% ι_sigmaRestrict_of_notMem N h, ι_sigmaRestrict_of_notMem N h, zero_comp]
    refine ⟨s ∪ t, ?_⟩
    have h4 := comp_sigmaRestrict_mono N (Finset.subset_union_right (s₁ := s)) h2
    rwa [Preadditive.sub_comp, Category.assoc, h3, sub_left_inj] at h4

end SatakeTheory.MainEquivalence
