import Canon.Lemmas.MicrolocalSheaf.Derived.StalkGerm
import Canon.Lemmas.MicrolocalSheaf.LocalToGlobal

/-!
# Complexes supported where a map is closed

Let `J` be a bounded below complex of flasque sheaves on `Z` whose stalk complexes are exact off a
closed set `S`, and `q : Z ⟶ Y` a map that is closed on `S`. Classes over the preimages of small
neighbourhoods of `y` are then the classes near the trace of the fibre on `S`, so that a map of
complexes into `q_* J` is a quasi-isomorphism as soon as it is bijective on these germs, and the
stalk of `q_* J` at `y` is acyclic when that trace is empty.

## Main results

* `TopCat.SheafComplex.exactAt_stalk_iff`, `TopCat.SheafComplex.relAcyclicAt_bot_iff`, `TopCat.SheafComplex.vanishesOff_sectionsSystem`.
* `TopCat.Sheaf.Microlocal.quasiIso_of_germBijective`.
* `TopCat.Sheaf.Microlocal.exactAt_stalk_pushforward`.
-/

universe v w u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

/-- A map closed on `S` has preimages of small neighbourhoods inside any neighbourhood of the
trace of a fibre on `S`. -/
theorem exists_opens_preimage_inter_subset {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {q : Z → Y} {S : Set Z} (hq : IsClosedMap (S.domRestrict q)) {W : Set Z} (hW : IsOpen W) {y : Y}
    (hy : q ⁻¹' {y} ∩ S ⊆ W) :
    ∃ V : Opens Y, y ∈ V ∧ q ⁻¹' V ∩ S ⊆ W := by
  refine ⟨⟨(S.domRestrict q '' (Subtype.val ⁻¹' Wᶜ))ᶜ,
    (hq _ (hW.isClosed_compl.preimage continuous_subtype_val)).isOpen_compl⟩, ?_, fun z hz ↦ ?_⟩
  · rintro ⟨s, hs, e⟩
    exact hs (hy ⟨e, s.2⟩)
  · by_contra hzW
    exact hz.1 ⟨⟨z, hz.2⟩, hzW, rfl⟩

namespace TopCat.CohomologicalSystem

variable {X : Type u} [TopologicalSpace X] {B : CohomologicalSystem.{w} X} {S : Set X}

/-- The system vanishes on the open sets disjoint from `S`. -/
def VanishesOff (B : CohomologicalSystem.{w} X) (S : Set X) : Prop :=
  ∀ (i : ℤ) (U : Opens X), Disjoint (U : Set X) S → ∀ a : B.H i U, a = 0

variable (hB : B.VanishesOff S) (hS : IsClosed S) {i : ℤ} {W T : Opens X}
include hB hS

/-- A class that vanishes near the trace of `S` vanishes. -/
theorem VanishesOff.eq_zero (hWT : W ≤ T) (hT : (T : Set X) ∩ S ⊆ W) {a : B.H i T}
    (ha : B.res i hWT a = 0) : a = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  let U : Opens X := T ⊓ ⟨Sᶜ, hS.isOpen_compl⟩
  have hU : Disjoint (U : Set X) S := Set.disjoint_left.2 fun _ hx hxS ↦ hx.2 hxS
  have hcov : T ≤ W ⊔ U := fun x hx ↦
    (em (x ∈ S)).elim (fun h ↦ Or.inl (hT ⟨hx, h⟩)) fun h ↦ Or.inr ⟨hx, h⟩
  obtain ⟨e, he⟩ := B.exists_δ_eq j W U (B.res _ (sup_le hWT inf_le_left) a)
    (by rw [B.res_res]; exact ha) (hB _ U hU _)
  rw [hB j (W ⊓ U) (hU.mono_left inf_le_right) e, map_zero] at he
  rw [← B.res_self _ a, ← B.res_res _ hcov (sup_le hWT inf_le_left), ← he, map_zero]

/-- Two classes that agree near the trace of `S` agree. -/
theorem VanishesOff.res_eq_res {U₁ U₂ : Opens X} {a : B.H i U₁} {b : B.H i U₂} (h₁ : T ≤ U₁)
    (h₂ : T ≤ U₂) (hW₁ : W ≤ U₁) (hW₂ : W ≤ U₂) (hT : (T : Set X) ∩ S ⊆ W)
    (h : B.res i hW₁ a = B.res i hW₂ b) : B.res i h₁ a = B.res i h₂ b := by
  refine sub_eq_zero.1 (hB.eq_zero hS (inf_le_right : W ⊓ T ≤ T)
    (fun z hz ↦ ⟨hT hz, hz.1⟩) ?_)
  have e := congrArg (B.res i (inf_le_left : W ⊓ T ≤ W)) h
  rw [B.res_res, B.res_res] at e
  rw [map_sub, B.res_res, B.res_res, sub_eq_zero]
  exact e

/-- A class near the trace of `S` extends. -/
theorem VanishesOff.exists_res_eq (hWT : W ≤ T) (hT : (T : Set X) ∩ S ⊆ W) (b : B.H i W) :
    ∃ a : B.H i T, B.res i hWT a = b := by
  let U : Opens X := T ⊓ ⟨Sᶜ, hS.isOpen_compl⟩
  have hU : Disjoint (U : Set X) S := Set.disjoint_left.2 fun _ hx hxS ↦ hx.2 hxS
  have hcov : T ≤ W ⊔ U := fun x hx ↦
    (em (x ∈ S)).elim (fun h ↦ Or.inl (hT ⟨hx, h⟩)) fun h ↦ Or.inr ⟨hx, h⟩
  obtain ⟨c, hc, -⟩ := B.exists_glue i W U b 0
    ((hB i (W ⊓ U) (hU.mono_left inf_le_right) _).trans (map_zero _).symm)
  exact ⟨B.res i hcov c, by rw [B.res_res]; exact hc⟩

end TopCat.CohomologicalSystem

namespace TopCat.SheafComplex

open TopCat.Sheaf.Microlocal

variable {R : Type u} [Ring R] {X : TopCat.{u}}
variable {F : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ}

/-- The stalk complex is exact in degree `k` exactly when the cocycles of degree `k` near the
point are coboundaries near it. -/
theorem exactAt_stalk_iff (x : X) (k : ℤ) :
    (((moduleStalk R x).mapHomologicalComplex (ComplexShape.up ℤ)).obj F).ExactAt k ↔
      ∀ (V : Opens X), x ∈ V → ∀ c : sec F k (V ⊓ ⊤), IsRelCocycle ⊥ c →
        ∃ (V' : Opens X) (h : V' ≤ V), x ∈ V' ∧
          IsRelCoboundary ⊥ (res F (inf_le_inf_right ⊤ h) c) := by
  rw [HomologicalComplex.exactAt_iff' _ (k - 1) k (k + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  constructor
  · intro h V hxV c hc
    obtain ⟨e, he⟩ := h ((F.X k).presheaf.germ (V ⊓ ⊤) x ⟨hxV, True.intro⟩ c)
      ((stalk_d_germ _ c).trans ((congrArg _ (hc.1 (k + 1))).trans (map_zero _)))
    obtain ⟨W, hxW, b, rfl⟩ := exists_sec_germ_eq e
    obtain ⟨V', hxV', h₁, h₂, heq⟩ := exists_res_eq ((stalk_d_germ hxW b).symm.trans he)
    refine ⟨V', h₂.trans inf_le_left, hxV',
      res F ((inf_le_left : V' ⊓ ⊤ ≤ V').trans h₁) b, isRel_bot _, ?_⟩
    rw [← res_diff, ← res_res (inf_le_left : V' ⊓ ⊤ ≤ V') h₁, heq, res_res]
  · intro h s hs
    obtain ⟨W, hxW, a, rfl⟩ := exists_sec_germ_eq s
    obtain ⟨V, hxV, h₁, _, e⟩ := exists_res_eq (a := diff F k (k + 1) W a) (b := 0) (hW := hxW)
      (((stalk_d_germ hxW a).symm.trans hs).trans (map_zero _).symm)
    have ha : IsRelCocycle ⊥ (res F ((inf_le_left : V ⊓ ⊤ ≤ V).trans h₁) a) := by
      refine ⟨fun j ↦ ?_, isRel_bot _⟩
      by_cases hj : k + 1 = j
      · subst hj
        rw [← res_diff, ← res_res (inf_le_left : V ⊓ ⊤ ≤ V) h₁, e, map_zero, map_zero]
      · exact diff_of_ne hj _
    obtain ⟨V', hV', hxV', b, -, hb⟩ := h V hxV _ ha
    refine ⟨(F.X (k - 1)).presheaf.germ (V' ⊓ ⊤) x ⟨hxV', True.intro⟩ b,
      (stalk_d_germ _ b).trans ?_⟩
    rw [hb]
    exact (germ_res_sec _ _ _).trans (germ_res_sec (C := F) ((inf_le_left : V ⊓ ⊤ ≤ V).trans h₁)
      (z := x) ⟨hV' hxV', True.intro⟩ _)

/-- The complex has exact germs at a point exactly when its stalk complex is exact. -/
theorem relAcyclicAt_bot_iff (x : X) :
    RelAcyclicAt F ⊥ ⊤ x ↔
      ∀ k, (((moduleStalk R x).mapHomologicalComplex (ComplexShape.up ℤ)).obj F).ExactAt k :=
  forall_congr' fun k ↦ (exactAt_stalk_iff x k).symm

/-- The system of sections of a complex with exact stalks off `S` vanishes off `S`. -/
theorem vanishesOff_sectionsSystem (hfl : ∀ i, (F.X i).IsFlasque) {n₀ : ℤ}
    (hb : ∀ i < n₀, IsZero (F.X i)) {S : Set X} (hoff : ∀ x ∉ S, ∀ k,
      (((moduleStalk R x).mapHomologicalComplex (ComplexShape.up ℤ)).obj F).ExactAt k) :
    (sectionsSystem F hfl hb).VanishesOff S := by
  intro i U hU a
  obtain ⟨c, rfl⟩ := cohomologyClass_surjective F a
  exact (cohomologyClass_eq_zero_iff F c).2 (isRelCoboundary_of_forall_relAcyclicAt hfl hb i U
    le_top (fun x hx ↦ (relAcyclicAt_bot_iff x).2 (hoff x (Set.disjoint_left.1 hU hx))) c.1
    ⟨c.2, isRel_bot _⟩)

end TopCat.SheafComplex

namespace TopCat.Sheaf.Microlocal

open CohomologicalSystem SheafComplex

variable {R : Type u} [Ring R] {Z Y : TopCat.{u}} {q : Z ⟶ Y}
  {J : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) Z) ℤ}

/-- The direct image of a complex of flasque sheaves consists of flasque sheaves. -/
theorem isFlasque_pushforward_X (hfl : ∀ i, (J.X i).IsFlasque) (i : ℤ) :
    ((((pushforward (ModuleCat.{u} R) q).mapHomologicalComplex _).obj J).X i).IsFlasque :=
  haveI := hfl i
  Sheaf.IsFlasque.pushforward_isFlasque (J.X i) q

/-- The direct image of a bounded below complex is bounded below. -/
theorem isZero_pushforward_X {m : ℤ} (hb : ∀ i < m, IsZero (J.X i)) :
    ∀ i < m, IsZero ((((pushforward (ModuleCat.{u} R) q).mapHomologicalComplex _).obj J).X i) :=
  fun i hi ↦ (pushforward (ModuleCat.{u} R) q).map_isZero (hb i hi)

variable {I : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) Y) ℤ}
  {u : I ⟶ ((pushforward (ModuleCat.{u} R) q).mapHomologicalComplex _).obj J} {S : Set Z}

/-- A map of complexes into a direct image of a complex supported on a set on which the map is
closed is a quasi-isomorphism when it is bijective on the germs at the traces of the fibres. -/
theorem quasiIso_of_germBijective (hflI : ∀ i, (I.X i).IsFlasque) {n₀ : ℤ}
    (hbI : ∀ i < n₀, IsZero (I.X i)) (hflJ : ∀ i, (J.X i).IsFlasque) {m₀ : ℤ}
    (hbJ : ∀ i < m₀, IsZero (J.X i)) (hS : IsClosed S) (hq : IsClosedMap (S.domRestrict q))
    (hoff : ∀ z ∉ S, ∀ k,
      (((moduleStalk R z).mapHomologicalComplex (ComplexShape.up ℤ)).obj J).ExactAt k)
    (h : ∀ (i : ℤ) (y : Y), (sectionsComparison u hflI hbI hflJ hbJ).GermInjective S i {y} ∧
      (sectionsComparison u hflI hbI hflJ hbJ).GermSurjective S i {y}) :
    QuasiIso u := by
  let D := ((pushforward (ModuleCat.{u} R) q).mapHomologicalComplex (ComplexShape.up ℤ)).obj J
  let v : I ⟶ ((pushforward (ModuleCat.{u} R) (𝟙 Y)).mapHomologicalComplex _).obj D :=
    { f := fun i ↦ u.f i, comm' := u.comm' }
  have hoffJ := vanishesOff_sectionsSystem hflJ hbJ hoff
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_stalk]
  intro y
  have e : ((moduleStalk R y).mapHomologicalComplex (ComplexShape.up ℤ)).map u =
      stalkComparison (𝟙 Y) v y := by
    refine HomologicalComplex.hom_ext _ _ fun j ↦ Presheaf.stalk_hom_ext _ fun U hU ↦ ?_
    exact (Presheaf.stalkFunctor_map_germ U y hU (u.f j).hom).trans
      (germ_stalkTranspose (g := 𝟙 Y) (v.f j).hom y U hU).symm
  rw [e]
  refine (quasiIsoAt_stalkComparison_iff (g := 𝟙 Y) (u := v) hflI hbI
    (isFlasque_pushforward_X hflJ) (isZero_pushforward_X hbJ) y i).2 ⟨fun V hV a W hW hyW ha ↦ ?_, fun W hyW b ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := cohomologyClass_surjective I a
    obtain ⟨e, -, he⟩ := (cohomologyClass_eq_zero_iff D _).1 ha
    refine (h i y).1 V hV (cohomologyClass I c) (Opens.comap q.hom W) (fun z hz ↦ hW hz)
      (fun z hz ↦ ?_) ?_
    · show q z ∈ W
      rw [Set.mem_singleton_iff.1 hz.2]
      exact hyW ⟨rfl, rfl⟩
    · exact (cohomologyClass_eq_zero_iff J _).2 ⟨e, isRel_bot _, he⟩
  · have hy : y ∈ W := hyW ⟨rfl, rfl⟩
    obtain ⟨c, rfl⟩ := cohomologyClass_surjective D b
    let c' : cocycles J i (Opens.comap q.hom W) := ⟨c.1, c.2⟩
    obtain ⟨V, hV, a, W', h₁, h₂, h₃, ha⟩ := (h i y).2 (Opens.comap q.hom W)
      (fun z hz ↦ show q z ∈ W by rw [Set.mem_singleton_iff.1 hz.2]; exact hy) (cohomologyClass J c')
    obtain ⟨V', hyV', hV'⟩ := exists_opens_preimage_inter_subset hq W'.isOpen (y := y)
      fun z hz ↦ h₃ ⟨hz.2, hz.1⟩
    let T : Opens Y := V' ⊓ V ⊓ W
    let U : Opens Z := Opens.comap q.hom T
    have hUV : U ≤ Opens.comap q.hom V := fun z hz ↦ hz.1.2
    have hUW : U ≤ Opens.comap q.hom W := fun z hz ↦ hz.2
    have key := hoffJ.res_eq_res hS (T := U) hUV hUW h₂ h₁
      (fun z hz ↦ hV' ⟨hz.1.1.1, hz.2⟩) ha
    obtain ⟨a₀, rfl⟩ := cohomologyClass_surjective I a
    obtain ⟨e, -, he⟩ := (cohomologyClass_eq_iff J _ _).1 key
    exact ⟨V, hV, cohomologyClass I a₀, T, fun z hz ↦ hz.2, fun z hz ↦ hz.1.2,
      fun z hz ↦ by rw [Set.mem_singleton_iff.1 hz.1]; exact ⟨⟨hyV', hV rfl⟩, hy⟩,
      (cohomologyClass_eq_iff D _ _).2 ⟨e, isRel_bot _, he⟩⟩

/-- The stalk of a direct image is acyclic at a point whose fibre misses the support, if the map
is closed on the support. -/
theorem exactAt_stalk_pushforward (hflJ : ∀ i, (J.X i).IsFlasque) {m₀ : ℤ}
    (hbJ : ∀ i < m₀, IsZero (J.X i)) (hq : IsClosedMap (S.domRestrict q))
    (hoff : ∀ z ∉ S, ∀ k,
      (((moduleStalk R z).mapHomologicalComplex (ComplexShape.up ℤ)).obj J).ExactAt k)
    {y : Y} (hy : ∀ z ∈ S, q z ≠ y) (k : ℤ) :
    (((moduleStalk R y).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((pushforward (ModuleCat.{u} R) q).mapHomologicalComplex _).obj J)).ExactAt k := by
  obtain ⟨V, hyV, hV⟩ := exists_opens_preimage_inter_subset hq isOpen_empty (y := y)
    fun z hz ↦ (hy z hz.2 hz.1).elim
  refine (relAcyclicAt_bot_iff y).1 (fun k W hyW c hc ↦ ?_) k
  have hd : Disjoint (Opens.comap q.hom (W ⊓ V ⊓ ⊤) : Set Z) S :=
    Set.disjoint_left.2 fun z hz hzS ↦ hV ⟨hz.1.2, hzS⟩
  let c' : cocycles J k (Opens.comap q.hom (W ⊓ V ⊓ ⊤)) :=
    ⟨SheafComplex.res _ (inf_le_inf_right ⊤ (inf_le_left : W ⊓ V ≤ W)) c, (hc.res _).1⟩
  obtain ⟨e, -, he⟩ := (cohomologyClass_eq_zero_iff J c').1
    (vanishesOff_sectionsSystem hflJ hbJ hoff k _ hd (cohomologyClass J c'))
  exact ⟨W ⊓ V, inf_le_left, ⟨hyW, hyV⟩, e, isRel_bot _, he⟩

end TopCat.Sheaf.Microlocal
