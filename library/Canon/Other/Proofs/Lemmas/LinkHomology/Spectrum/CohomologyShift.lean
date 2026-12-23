import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.CohomologyClasses
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SmallCochains
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Constructions

/-!
# Shifts of cohomology modulo two with their Steenrod square

Relations between pairs that move the degrees of classes and of non-zero second Steenrod squares
by a fixed amount: homotopy equivalence, excision, the connecting map of an acyclic subspace, and
the collapse of a closed subspace with a neighbourhood that deforms into it.
-/

noncomputable section

open Finset Topology

namespace Canon.ModTwoCochain

open Canon.LinkHomology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {𝒜 : Set (Set X)} {ℬ : Set (Set Y)} {𝒞 : Set (Set Z)} {m n k l : ℕ}

/-- The first pair has the classes of the second `k` degrees higher, by linear equivalences that
commute with the second Steenrod squares, and none below degree `k`. -/
structure IsShift (𝒜 : Set (Set X)) (ℬ : Set (Set Y)) (k : ℕ) : Prop where
  exists_equiv : ∃ e : ∀ a b : ℕ, a = b + k → (Classes 𝒜 a ≃ₗ[ZMod 2] Classes ℬ b),
    ∀ (a b a' b' : ℕ) (ha : a' = a + 2) (hb : b' = b + 2) (h : a = b + k) (h' : a' = b' + k)
      (x : Classes 𝒜 a), e a' b' h' (squareClass 𝒜 ha x) = squareClass ℬ hb (e a b h x)
  below : ∀ n < k, IsAcyclic 𝒜 n

theorem IsShift.isAcyclic_iff (h : IsShift 𝒜 ℬ k) (n : ℕ) :
    IsAcyclic 𝒜 (n + k) ↔ IsAcyclic ℬ n := by
  obtain ⟨e, -⟩ := h.exists_equiv
  rw [← subsingleton_classes_iff, ← subsingleton_classes_iff]
  exact (e _ n rfl).toEquiv.subsingleton_congr

theorem IsShift.hasSquare_iff (h : IsShift 𝒜 ℬ k) (m : ℕ) :
    HasSquare 𝒜 (m + k) ↔ HasSquare ℬ m := by
  obtain ⟨e, he⟩ := h.exists_equiv
  have he' := he (m + k) m (m + k + 2) (m + 2) rfl rfl rfl (by omega)
  rw [hasSquare_iff_squareClass, hasSquare_iff_squareClass]
  refine ⟨fun ⟨x, hx⟩ => ⟨e _ _ rfl x, ?_⟩, fun ⟨y, hy⟩ => ⟨(e _ m rfl).symm y, fun h0 => hy ?_⟩⟩
  · rw [← he' x]
    exact fun h0 => hx ((map_eq_zero_iff _ (LinearEquiv.injective _)).1 h0)
  · have := he' ((e _ m rfl).symm y)
    rw [h0, map_zero, LinearEquiv.apply_symm_apply] at this
    exact this.symm

theorem IsClassIso.isShift {φ : C(X, Y)} (h : IsClassIso φ 𝒜 ℬ) : IsShift 𝒜 ℬ 0 := by
  refine ⟨⟨fun a b hab => ?_, fun a b a' b' ha hb hab hab' x => ?_⟩,
    fun _ hn => absurd hn (Nat.not_lt_zero _)⟩
  · obtain rfl : a = b := hab
    exact (LinearEquiv.ofBijective _ (h.bijective_pullbackClass a)).symm
  · obtain rfl : a = b := hab
    obtain rfl : a' = b' := hab'
    have key : ∀ n y, pullbackClass φ h.mapsFamily n
        ((LinearEquiv.ofBijective _ (h.bijective_pullbackClass n)).symm y) = y :=
      fun n y => (LinearEquiv.ofBijective _ (h.bijective_pullbackClass n)).apply_symm_apply y
    apply (h.bijective_pullbackClass a').1
    rw [pullbackClass_squareClass]
    exact (key a' _).trans (congrArg _ (key a x).symm)

theorem IsShift.symm (h : IsShift 𝒜 ℬ 0) : IsShift ℬ 𝒜 0 := by
  obtain ⟨e, he⟩ := h.exists_equiv
  refine ⟨⟨fun a b hab => (e b a hab.symm).symm, fun a b a' b' ha hb hab hab' x => ?_⟩,
    fun _ hn => absurd hn (Nat.not_lt_zero _)⟩
  rw [LinearEquiv.symm_apply_eq, he b a b' a' hb ha hab.symm hab'.symm,
    LinearEquiv.apply_symm_apply]

theorem IsShift.trans (h : IsShift 𝒜 ℬ k) (h' : IsShift ℬ 𝒞 l) : IsShift 𝒜 𝒞 (l + k) := by
  obtain ⟨e, he⟩ := h.exists_equiv
  obtain ⟨e', he'⟩ := h'.exists_equiv
  refine ⟨⟨fun a c hac => (e a (c + l) (by omega)).trans (e' (c + l) c rfl),
    fun a c a' c' ha hc hac hac' x => ?_⟩, fun n hn => ?_⟩
  · simp only [LinearEquiv.trans_apply]
    rw [he a (c + l) a' (c' + l) ha (by omega) (by omega) (by omega),
      he' (c + l) c (c' + l) c' (by omega) hc rfl rfl]
  · rcases lt_or_ge n k with hk | hk
    · exact h.below n hk
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_comm k i]
      exact (h.isAcyclic_iff i).2 (h'.below i (by omega))

/-- Where there are no classes in the target degree there is no non-zero square. -/
theorem IsAcyclic.not_hasSquare (h : IsAcyclic 𝒜 (m + 2)) : ¬ HasSquare 𝒜 m :=
  fun ⟨_, hf, hne⟩ => hne (h _ hf.square)

/-- Where there are no classes there is no non-zero square. -/
theorem IsAcyclic.not_hasSquare_self (h : IsAcyclic 𝒜 m) : ¬ HasSquare 𝒜 m := by
  rintro ⟨f, hf, hne⟩
  have h1 := (h f hf).square_add (f := (0 : Cochain X m)) ⟨.zero, map_zero _⟩
  rw [zero_add, show ModTwoCochain.square (0 : Cochain X m) = 0 from
    cupOmitting_zero_left _ _, add_zero] at h1
  exact hne h1

/-- The identity as a homotopy. -/
def constHomotopy (X : Type) [TopologicalSpace X] : C(X × ℝ, X) :=
  ⟨Prod.fst, continuous_fst⟩

/-- Maps of pairs that are inverse up to homotopies within the families. -/
theorem isClassIso_of_homotopyInverse {φ : C(X, Y)} {ψ : C(Y, X)} (hφ : MapsFamily φ 𝒜 ℬ)
    (hψ : MapsFamily ψ ℬ 𝒜) (H : C(X × ℝ, X)) (hH0 : ∀ x, H (x, 0) = x)
    (hH1 : ∀ x, H (x, 1) = ψ (φ x)) (hH : ∀ A ∈ 𝒜, ∃ B ∈ 𝒜, Set.MapsTo H (A ×ˢ Set.univ) B)
    (K : C(Y × ℝ, Y)) (hK0 : ∀ y, K (y, 0) = y) (hK1 : ∀ y, K (y, 1) = φ (ψ y))
    (hK : ∀ B ∈ ℬ, ∃ B' ∈ ℬ, Set.MapsTo K (B ×ˢ Set.univ) B') :
    IsClassIso φ 𝒜 ℬ where
  mapsFamily := hφ
  surjective f hf := ⟨pullback ψ f, hf.pullback hψ, isRelCoboundary_pullback_add H
    (φ₀ := ContinuousMap.id X) (φ₁ := ψ.comp φ) hH0 hH1 hH hf⟩
  injective g hg h := by
    have := isRelCoboundary_pullback_add K
      (φ₀ := ContinuousMap.id Y) (φ₁ := φ.comp ψ) hK0 hK1 hK hg
    rw [pullback_id, add_comm] at this
    exact this.of_add (h.pullback hψ)

/-- A homeomorphism of pairs. -/
theorem isClassIso_homeomorph (e : X ≃ₜ Y) {A : Set X} {B : Set Y} (h : e ⁻¹' B = A) :
    IsClassIso (e : C(X, Y)) {A} {B} := by
  subst h
  refine isClassIso_of_homotopyInverse (ψ := (e.symm : C(Y, X)))
    (mapsFamily_singleton fun x hx => hx) (mapsFamily_singleton fun y hy => ?_)
    (constHomotopy X) (fun _ => rfl) (fun x => (e.symm_apply_apply x).symm) ?_
    (constHomotopy Y) (fun _ => rfl) (fun y => (e.apply_symm_apply y).symm) ?_
  · show e (e.symm y) ∈ B
    rwa [e.apply_symm_apply]
  · exact fun A hA => ⟨A, hA, fun z hz => hz.1⟩
  · exact fun A hA => ⟨A, hA, fun z hz => hz.1⟩

/-- A set into which the space deforms, staying in it, carries all the cohomology. -/
theorem isAcyclic_of_deformation {M : Set X} (H : C(X × ℝ, X)) (hH0 : ∀ x, H (x, 0) = x)
    (hH1 : ∀ x, H (x, 1) ∈ M) (hH : Set.MapsTo H (M ×ˢ Set.univ) M) (n : ℕ) :
    IsAcyclic {M} n := by
  intro f hf
  have h := isRelCoboundary_pullback_add H (φ₀ := ContinuousMap.id X) (φ₁ := H.comp (slice X 1))
    (𝒜 := {M}) (ℬ := {M}) hH0 (fun x => rfl)
        (fun A hA => ⟨M, rfl, (Set.mem_singleton_iff.1 hA) ▸ hH⟩) hf
  have hz : pullback (H.comp (slice X 1)) f = 0 := funext fun σ =>
    hf.1 _ (isSmall_singleton.2 (Set.range_subset_iff.2 fun t => hH1 _))
  rwa [hz, pullback_id, zero_add] at h

section Connecting

variable {M B : Set X}

theorem isRelCochain_of_pair {f : Cochain X n} (hf : IsRelCochain {M, B} f) :
    IsRelCochain {M} f :=
  fun σ hσ => hf σ (isSmall_pair.2 (Or.inl (isSmall_singleton.1 hσ)))

theorem pullback_inclusion_eq_zero {f : Cochain X n} (hf : IsRelCochain {M, B} f) :
    pullback (inclusion B) f = 0 :=
  funext fun τ => hf _ (isSmall_pair.2 (Or.inr (Set.range_subset_iff.2 fun t => (τ t).2)))

theorem isRelCocycle_coboundary {y : Cochain X n} (hy : IsRelCochain {M} y)
    (h : modTwoCoboundary B n (pullback (inclusion B) y) = 0) :
    IsRelCocycle {M, B} (modTwoCoboundary X n y) :=
  ⟨hy.coboundary.pair (by rw [← coboundary_pullback, h]), coboundary_coboundary _⟩

theorem isRelCoboundary_coboundary {w : Cochain X n} (hw : IsRelCochain {M} w)
    (h : IsRelCoboundary {(Subtype.val ⁻¹' M : Set B)} (pullback (inclusion B) w)) :
    IsRelCoboundary {M, B} (modTwoCoboundary X n w) := by
  cases n with
  | zero => exact ⟨w, hw.pair h, rfl⟩
  | succ n =>
    obtain ⟨a, ha, hay⟩ := h
    refine ⟨w + modTwoCoboundary X n (extend a), (hw.add (extend_isRelCochain ha).coboundary).pair
      (by rw [pullback_add, ← coboundary_pullback, pullback_extend, hay, add_self_eq_zero]), ?_⟩
    rw [map_add, coboundary_coboundary, add_zero]

theorem classMk_coboundary_eq {y y' : Cochain X n} (hy : IsRelCochain {M} y)
    (hy' : IsRelCochain {M} y') (hc : IsRelCocycle {M, B} (modTwoCoboundary X n y))
    (hc' : IsRelCocycle {M, B} (modTwoCoboundary X n y'))
    (h : IsRelCoboundary {(Subtype.val ⁻¹' M : Set B)}
      (pullback (inclusion B) y + pullback (inclusion B) y')) :
    classMk hc = classMk hc' :=
  classMk_eq hc hc' (by
    rw [← map_add]
    exact isRelCoboundary_coboundary (hy.add hy') h)

variable (M B) in
/-- The connecting map: a class of `B` relative to `M ∩ B` goes to the coboundary of an
extension, one degree higher. -/
def connectingClass (n : ℕ) :
    Classes {(Subtype.val ⁻¹' M : Set B)} n →ₗ[ZMod 2] Classes {M, B} (n + 1) :=
  Submodule.liftQ _ ((AddMonoidHom.mk'
    (fun f : relCocycles {(Subtype.val ⁻¹' M : Set B)} n =>
      classMk (isRelCocycle_coboundary (extend_isRelCochain f.2.1)
        (by rw [pullback_extend]; exact f.2.2)))
    fun f g => by
      rw [← classMk_add]
      refine classMk_eq _ _ ?_
      rw [← map_add, ← map_add]
      refine isRelCoboundary_coboundary ((extend_isRelCochain (f + g).2.1).add
        ((extend_isRelCochain f.2.1).add (extend_isRelCochain g.2.1))) ?_
      rw [pullback_add, pullback_add, pullback_extend, pullback_extend, pullback_extend,
        Submodule.coe_add, add_self_eq_zero]
      exact .zero).toZModLinearMap 2) fun f hf => (classMk_eq_zero _).2
        (isRelCoboundary_coboundary (extend_isRelCochain f.2.1)
          (by rw [pullback_extend]; exact hf))

theorem connectingClass_classMk {y : Cochain X n} (hy : IsRelCochain {M} y)
    (hf : IsRelCocycle {(Subtype.val ⁻¹' M : Set B)} (pullback (inclusion B) y)) :
    connectingClass M B n (classMk hf) = classMk (isRelCocycle_coboundary hy hf.2) :=
  classMk_coboundary_eq (extend_isRelCochain hf.1) hy _ _ (by
    rw [pullback_extend, add_self_eq_zero]
    exact .zero)

/-- If the classes relative to `M` vanish, those relative to `M` and `B` are the classes of `B`
relative to `M ∩ B`, one degree higher, with the same squares. -/
theorem isShift_connecting (hM : ∀ n, IsAcyclic {M} n) :
    IsShift {M, B} {(Subtype.val ⁻¹' M : Set B)} 1 := by
  have hmaps : MapsFamily (inclusion B) {(Subtype.val ⁻¹' M : Set B)} {M} :=
    mapsFamily_singleton fun _ h => h
  have hbij : ∀ n, Function.Bijective (connectingClass M B n) := fun n => by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun z => ?_⟩
    · obtain ⟨f, hf, rfl⟩ := classMk_surjective x
      obtain ⟨c, hc, hcy⟩ := (classMk_eq_zero _).1 hx
      have h := hM n (extend f + c) ⟨(extend_isRelCochain hf.1).add (isRelCochain_of_pair hc),
        by rw [map_add, hcy, add_self_eq_zero]⟩
      have h' := h.pullback hmaps
      rw [pullback_add, pullback_extend, pullback_inclusion_eq_zero hc, add_zero] at h'
      exact (classMk_eq_zero hf).2 h'
    · obtain ⟨z, hz, rfl⟩ := classMk_surjective z
      obtain ⟨y, hy, hyz⟩ := hM (n + 1) z ⟨isRelCochain_of_pair hz.1, hz.2⟩
      have hyc : IsRelCocycle {(Subtype.val ⁻¹' M : Set B)} (pullback (inclusion B) y) :=
        ⟨hy.pullback hmaps, by rw [coboundary_pullback, hyz, pullback_inclusion_eq_zero hz.1]⟩
      refine ⟨classMk hyc, ?_⟩
      subst hyz
      exact connectingClass_classMk hy hyc
  refine ⟨⟨fun a b hab => ?_, fun a b a' b' ha hb hab hab' x => ?_⟩, fun n hn => ?_⟩
  · subst hab
    exact (LinearEquiv.ofBijective _ (hbij b)).symm
  · subst hab hb
    subst hab'
    apply (hbij (b + 2)).1
    refine ((LinearEquiv.ofBijective _ (hbij (b + 2))).apply_symm_apply _).trans ?_
    obtain ⟨f, rfl⟩ := (hbij b).2 x
    refine Eq.trans ?_ (congrArg (fun z => connectingClass M B (b + 2) (squareClass _ rfl z))
      ((LinearEquiv.ofBijective _ (hbij b)).symm_apply_apply f).symm)
    obtain ⟨f, hf, rfl⟩ := classMk_surjective f
    let y := extend f
    let w := cupOmitting 3 y (modTwoCoboundary X b y) (b + 2) + cupOmitting 4 y y (b + 2)
    have hy : IsRelCochain {M} y := extend_isRelCochain hf.1
    have hw : IsRelCochain {M} w := (hy.cupOmitting 3 _ _).add (hy.cupOmitting 4 _ _)
    have hwB : pullback (inclusion B) w = square f := by
      rw [pullback_add, ← cupOmitting_pullback, ← cupOmitting_pullback, ← coboundary_pullback,
        pullback_extend, hf.2, cupOmitting_zero_right, zero_add]
      rfl
    refine classMk_eq (IsRelCocycle.square (isRelCocycle_coboundary hy
      (by rw [pullback_extend]; exact hf.2))) _ ?_
    rw [← square_coboundary, ← map_add]
    refine isRelCoboundary_coboundary (hw.add (extend_isRelCochain hf.square.1)) ?_
    rw [pullback_add, hwB, pullback_extend, add_self_eq_zero]
    exact .zero
  · obtain rfl : n = 0 := by omega
    intro f hf
    exact hM 0 f ⟨isRelCochain_of_pair hf.1, hf.2⟩

end Connecting

/-- A space with a point that has a neighbourhood deforming to it inside the space, through maps
fixing the point and keeping the neighbourhood. -/
def IsWellPointed (X : Type) [TopologicalSpace X] (x₀ : X) : Prop :=
  IsClosed ({x₀} : Set X) ∧ ∃ (W : Set X) (H : C(X × ℝ, X)), IsOpen W ∧ x₀ ∈ W ∧
    (∀ x, H (x, 0) = x) ∧ (∀ t, H (x₀, t) = x₀) ∧ Set.MapsTo H (W ×ˢ Set.univ) W ∧
    ∀ x ∈ W, H (x, 1) = x₀

/-- Classes relative to a point are those relative to such a neighbourhood. -/
theorem isClassIso_neighbourhood {x₀ : X} {W : Set X} (hW : x₀ ∈ W) (H : C(X × ℝ, X))
    (hH0 : ∀ x, H (x, 0) = x) (hHx : ∀ t, H (x₀, t) = x₀)
    (hHW : Set.MapsTo H (W ×ˢ Set.univ) W) (hH1 : ∀ x ∈ W, H (x, 1) = x₀) :
    IsClassIso (ContinuousMap.id X) {{x₀}} {W} := by
  refine isClassIso_of_homotopyInverse (ψ := H.comp (slice X 1))
    (mapsFamily_singleton (Set.mapsTo_singleton.2 hW)) (mapsFamily_singleton fun x hx => hH1 x hx)
    H hH0 (fun _ => rfl) (fun A hA => ⟨{x₀}, rfl, ?_⟩) H hH0 (fun _ => rfl)
    (fun B hB => ⟨W, rfl, Set.mem_singleton_iff.1 hB ▸ hHW⟩)
  rintro ⟨x, t⟩ ⟨hx, -⟩
  rw [Set.mem_singleton_iff.1 hA] at hx
  obtain rfl : x = x₀ := hx
  exact hHx t

variable {P S : Type} [TopologicalSpace P] [TopologicalSpace S]

/-- Collapsing a closed subspace `q ⁻¹' {s₀}` that has an open neighbourhood `U` deforming into
it: the classes of the quotient relative to the point are those of the space relative to `U`,
and the point is again one with such a neighbourhood. -/
theorem collapse {q : C(P, S)} (hq : IsQuotientMap q) {s₀ : S} {U : Set P} (hU : IsOpen U)
    (hclosed : IsClosed (q ⁻¹' {s₀})) (hKU : q ⁻¹' {s₀} ⊆ U)
    (hinj : ∀ p p', q p = q p' → q p ≠ s₀ → p = p')
    (H : C(P × ℝ, P)) (hH0 : ∀ p, H (p, 0) = p) (hHK : ∀ p t, q p = s₀ → q (H (p, t)) = s₀)
    (hHU : Set.MapsTo H (U ×ˢ Set.univ) U) (hH1 : ∀ p ∈ U, q (H (p, 1)) = s₀) :
    IsShift ({{s₀}} : Set (Set S)) {U} 0 ∧ IsWellPointed S s₀ := by
  have hs : IsClosed ({s₀} : Set S) := hq.isClosed_preimage.1 hclosed
  obtain ⟨p₀, hp₀⟩ := hq.surjective s₀
  have hsat : q ⁻¹' (q '' U) = U := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro p ⟨p', hp', he⟩
    by_cases h : q p = s₀
    · exact hKU h
    · exact (hinj p p' he.symm h).symm ▸ hp'
  have hV : IsOpen (q '' U) := hq.isOpen_preimage.1 (by rwa [hsat])
  let g : S × ℝ → S := fun z => q (H (Function.surjInv hq.surjective z.1, z.2))
  have hg : ∀ p t, g (q p, t) = q (H (p, t)) := fun p t => by
    have he : q (Function.surjInv hq.surjective (q p)) = q p := Function.surjInv_eq _ _
    show q (H (Function.surjInv hq.surjective (q p), t)) = _
    by_cases h : q p = s₀
    · rw [hHK _ _ (he.trans h), hHK _ _ h]
    · rw [hinj _ _ he (he.symm ▸ h)]
  let G : C(S × ℝ, S) := ⟨g, hq.continuous_lift_prod_left (by
    simp only [hg]
    exact q.continuous.comp H.continuous)⟩
  have hG0 : ∀ s, G (s, 0) = s := fun s => by
    obtain ⟨p, rfl⟩ := hq.surjective s
    exact (hg p 0).trans (congrArg q (hH0 p))
  have hGx : ∀ t, G (s₀, t) = s₀ := fun t => by
    rw [← hp₀]
    exact (hg p₀ t).trans ((hHK p₀ t hp₀).trans hp₀.symm)
  have hGV : Set.MapsTo G ((q '' U) ×ˢ Set.univ) (q '' U) := by
    rintro ⟨s, t⟩ ⟨⟨p, hp, rfl⟩, -⟩
    exact ⟨H (p, t), hHU ⟨hp, trivial⟩, (hg p t).symm⟩
  have hG1 : ∀ s ∈ q '' U, G (s, 1) = s₀ := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hg p 1).trans (hH1 p hp)
  have hsV : s₀ ∈ q '' U := ⟨p₀, hKU hp₀, hp₀⟩
  refine ⟨?_, hs, q '' U, G, hV, hsV, hG0, hGx, hGV, hG1⟩
  -- remove the point downstairs and the collapsed set upstairs
  let O : Set S := {s₀}ᶜ
  have hO : IsOpen O := hs.isOpen_compl
  let r : (q ⁻¹' O : Set P) → O := O.restrictPreimage q
  have hr : Function.Bijective r := by
    refine ⟨fun a b hab => Subtype.ext (hinj _ _ (congrArg Subtype.val hab) a.2), fun s => ?_⟩
    obtain ⟨p, hp⟩ := hq.surjective s.1
    exact ⟨⟨p, show q p ∈ O from hp.symm ▸ s.2⟩, Subtype.ext hp⟩
  have hrq : IsQuotientMap r := hq.restrictPreimage_isOpen hO
  let e : (q ⁻¹' O : Set P) ≃ₜ O :=
    { Equiv.ofBijective r hr with
      continuous_toFun := hrq.continuous
      continuous_invFun := hrq.continuous_iff.2 (by
        convert continuous_id
        exact funext fun a => (Equiv.ofBijective r hr).symm_apply_apply a) }
  have he : e ⁻¹' (Subtype.val ⁻¹' (q '' U)) = Subtype.val ⁻¹' U := by
    ext a
    show q a.1 ∈ q '' U ↔ a.1 ∈ U
    rw [← Set.mem_preimage, hsat]
  have h1 := (isClassIso_neighbourhood hsV G hG0 hGx hGV hG1).isShift
  have h2 := (isClassIso_excision hV hO (Set.eq_univ_of_forall fun s => by
    by_cases h : s = s₀
    · exact Or.inl (h ▸ hsV)
    · exact Or.inr h)).isShift
  have h3 := (isClassIso_excision hU (hO.preimage q.continuous) (Set.eq_univ_of_forall fun p => by
    by_cases h : q p = s₀
    · exact Or.inl (hKU h)
    · exact Or.inr h)).isShift
  exact h1.trans (h2.symm.trans ((isClassIso_homeomorph e he).isShift.symm.trans h3))

end Canon.ModTwoCochain

end
