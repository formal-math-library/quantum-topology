/-
Descending symmetric homeomorphisms and lifting isotopies of the marked sphere.
-/
import Canon.Lemmas.Surface.BirmanHilden.Kernel
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Lemmas.Topology.IsotopyHomeomorph
import Canon.Surface.Homeotopy

/-!
# Descending symmetric homeomorphisms

Two surjections of a compact space onto Hausdorff spaces with the same fibres differ by a
homeomorphism; so a homeomorphism that commutes with an involution descends to the orbit space.
An isotopy of the marked sphere lifts, so a homeomorphism over one isotopic to the identity is
isotopic to the identity or to the deck transformation.

## Main results

* `Surface.BirmanHilden.exists_homeomorph_of_fibres`.
* `Surface.BirmanHilden.exists_descend`.
* `Surface.BirmanHilden.isotopicThrough_homeoGroup_of_preserving`: isotopies to the identity
  preserve orientation at every stage.
* `Surface.BirmanHilden.isotopicThrough_one_or_deck`.
* `Surface.BirmanHilden.ncard_branchSet`.
-/

open OnePoint Set Topology unitInterval
open Homeomorph (IsotopicThrough)
open Braid.SphereMotion

noncomputable section

namespace Surface.BirmanHilden

/-- There are `n + 1` marked points. -/
theorem ncard_branchSet (n : ℕ) : (branchSet n).ncard = n + 1 := by
  have hinj : Function.Injective fun k : Fin n => (((k.val : ℂ)) : OnePoint ℂ) := fun i j h =>
    Fin.ext (Nat.cast_injective (OnePoint.coe_injective h))
  have h : ((↑) : ℂ → OnePoint ℂ) '' natPoints n =
      range fun k : Fin n => ((k.val : ℂ) : OnePoint ℂ) :=
    (range_comp _ _).symm
  rw [branchSet, h, ncard_insert_of_notMem (by rintro ⟨k, hk⟩; exact coe_ne_infty _ hk) (finite_range _),
    ncard_range_of_injective hinj, Nat.card_fin]

/-- Surjections of a compact space onto Hausdorff spaces with equal fibres differ by a
homeomorphism. -/
theorem exists_homeomorph_of_fibres {S T T' : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace T'] [CompactSpace S] [T2Space T] [T2Space T'] {q : S → T} {q' : S → T'}
    (hq : Continuous q) (hq' : Continuous q') (hs : Function.Surjective q)
    (hs' : Function.Surjective q') (h : ∀ x y, q x = q y ↔ q' x = q' y) :
    ∃ e : T ≃ₜ T', ∀ x, e (q x) = q' x := by
  have : CompactSpace T := ⟨hs.range_eq ▸ isCompact_range hq⟩
  choose r hr using hs
  choose r' hr' using hs'
  let e : T ≃ T' :=
    { toFun := fun z => q' (r z)
      invFun := fun z => q (r' z)
      left_inv := fun z => by dsimp only; rw [← (h _ _).2 (hr' (q' (r z))).symm, hr]
      right_inv := fun z => by dsimp only; rw [← (h _ _).1 (hr (q (r' z))).symm, hr'] }
  have heq : ∀ x, e (q x) = q' x := fun x => (h _ _).1 (hr (q x))
  have hcont : Continuous e :=
    (hq.isClosedMap.isQuotientMap hq fun z => ⟨_, hr z⟩).continuous_iff.2
      (hq'.congr fun x => (heq x).symm)
  exact ⟨hcont.homeoOfEquivCompactToT2, heq⟩

/-- A homeomorphism that commutes with `ι` descends to the space of orbits of `ι`. -/
theorem exists_descend {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [CompactSpace S]
    [T2Space T] {q : S → T} (hq : Continuous q) (hs : Function.Surjective q) {ι : S → S}
    (hfib : ∀ x y, q x = q y ↔ y = x ∨ y = ι x) (f : S ≃ₜ S) (hcomm : ∀ x, f (ι x) = ι (f x)) :
    ∃ g : T ≃ₜ T, ∀ x, g (q x) = q (f x) :=
  exists_homeomorph_of_fibres hq (hq.comp f.continuous) hs (hs.comp f.surjective) fun x y => by
    rw [hfib, hfib, ← hcomm, f.injective.eq_iff,
      f.injective.eq_iff]

section Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S]
  [IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) S] {o : Manifold.Orientation J S} {P : Set S}

omit [T2Space S] in
/-- A homeomorphism is in the group when it preserves orientation and the marked set. -/
theorem mem_homeoGroup_iff {f : S ≃ₜ S} :
    f ∈ homeoGroup o P ↔ o.HomeomorphPreserves o f ∧ f '' P = P :=
  ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun _ hx =>
    (J.disjoint_interior_boundary.ne_of_mem BoundarylessManifold.isInteriorPoint hx rfl).elim,
    h.2⟩⟩

/-- An isotopy to the identity that keeps the marked set runs through the group. -/
theorem isotopicThrough_homeoGroup_of_preserving {f : S ≃ₜ S}
    (h : IsotopicThrough (Homeomorph.preserving P) f 1) :
    IsotopicThrough (homeoGroup o P) f 1 := by
  obtain ⟨K, hK0, hK1, hK⟩ := Homeomorph.isotopicThrough_iff.1 h.symm
  choose F hFP hFK using hK
  have hFc : Continuous fun p : I × S => F p.1 p.2 := by simpa only [hFK] using K.continuous
  have hF0 : F 0 = 1 := Homeomorph.ext fun y => (hFK 0 y).trans (hK0 y)
  have hF1 : F 1 = f := Homeomorph.ext fun y => (hFK 1 y).trans (hK1 y)
  have hmem : ∀ t, F t ∈ homeoGroup o P := fun t => mem_homeoGroup_iff.2
    ⟨homeomorphPreserves_of_isotopy hFc hF0
      (fun _ _ _ => BoundarylessManifold.isInteriorPoint) t, hFP t⟩
  have h' := Homeomorph.isotopicThrough_of_family hFc hmem
  rw [hF0, hF1] at h'
  exact h'.symm

/-- An isotopy to the identity through all homeomorphisms runs through the group without marked
points. -/
theorem isotopicThrough_homeoGroup_of_top {f : S ≃ₜ S}
    (h : IsotopicThrough (⊤ : Subgroup (S ≃ₜ S)) f 1) :
    IsotopicThrough (homeoGroup o (∅ : Set S)) f 1 :=
  isotopicThrough_homeoGroup_of_preserving (h.mono_group fun k _ => image_empty k)

end Isotopy

/-- **Lifts of maps isotopic to the identity.**  A homeomorphism over one that is isotopic to the
identity on the marked sphere is isotopic to the identity, or becomes so after the deck
transformation. -/
theorem isotopicThrough_one_or_deck {n : ℕ} {S : Type*} [TopologicalSpace S]
    [LocallyPathConnectedSpace S] {q : S → OnePoint ℂ} (hn : 1 ≤ n) (hq : IsBranchedOver n q)
    {ι : S ≃ₜ S} (hι : ∀ x, q (ι x) = q x) (hne : (ι : S → S) ≠ id) {f : S ≃ₜ S}
    {g : OnePoint ℂ ≃ₜ OnePoint ℂ} (hfg : ∀ x, q (f x) = g (q x))
    (hg : IsotopicThrough (markedGroup n) g 1) :
    IsotopicThrough (⊤ : Subgroup (S ≃ₜ S)) f 1 ∨
      IsotopicThrough (⊤ : Subgroup (S ≃ₜ S)) (ι * f) 1 := by
  obtain ⟨K, hK0, hK1, hK⟩ := Homeomorph.isotopicThrough_iff.1 hg.symm
  choose G hGP hGK using hK
  have hGc : Continuous fun p : I × OnePoint ℂ => G p.1 p.2 := by
    simpa only [hGK] using K.continuous
  let Gr : ℝ → OnePoint ℂ ≃ₜ OnePoint ℂ := fun t => G (projIcc 0 1 zero_le_one t)
  obtain ⟨a, -, -, ha, -⟩ := exists_fiber hq
  have hproj : Continuous fun y : ℝ × OnePoint ℂ => (projIcc 0 1 zero_le_one y.1, y.2) :=
    (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
  have hGr0 : Gr 0 = 1 := Homeomorph.ext fun z => by
    simp only [Gr, projIcc_left, hGK]
    exact hK0 z
  have hGr1 : Gr 1 = g := Homeomorph.ext fun z => by
    simp only [Gr, projIcc_right, hGK]
    exact hK1 z
  obtain ⟨L, hL, -, hLq, hLa⟩ := exists_lift_family (G := Gr) hn hq (hGc.comp hproj)
    ((continuous_symm_family hGc).comp hproj) (fun t => hGP _) (a := a) (a' := a) ha
    (by rw [hGr0]; rfl)
  have hL0 : L 0 = 1 := Homeomorph.ext fun y => by
    refine congrFun (eq_of_lift_eq hq (L 0).continuous continuous_id (fun z => ?_) (fun _ => rfl)
      (a := a) (by rw [ha]; exact (basePoint n).2) hLa) y
    rw [hLq, hGr0]
    rfl
  have hiso : IsotopicThrough (⊤ : Subgroup (S ≃ₜ S)) (L 1) 1 := by
    have h := Homeomorph.isotopicThrough_of_family (F := fun t : I => L (t : ℝ))
      (hL.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      fun t => Subgroup.mem_top (L t)
    simp only [Icc.coe_zero, Icc.coe_one, hL0] at h
    exact h.symm
  have hover : ∀ k : S ≃ₜ S, (∀ x, q (k x) = g (q x)) → k a = L 1 a → k = L 1 := by
    intro k hk hka
    refine Homeomorph.ext fun y => ?_
    have h := congrFun (eq_of_lift_eq hq (k.symm.continuous.comp (L 1).continuous) continuous_id
      (fun z => ?_) (fun _ => rfl) (a := a) (by rw [ha]; exact (basePoint n).2)
      (by simp [← hka])) y
    · have h2 := congrArg k h
      simpa using h2.symm
    · apply g.injective
      rw [← hk, Function.comp_apply, k.apply_symm_apply, hLq, hGr1]
  have hab : q (f a) = q (L 1 a) := by rw [hfg, hLq, hGr1]
  rcases hq.eq_or_eq_deck ι.continuous hι hne hab.symm with h | h
  · rw [hover f hfg h.symm]
    exact Or.inl hiso
  · refine Or.inr ?_
    rw [hover (ι * f) (fun x => (hι (f x)).trans (hfg x)) h.symm]
    exact hiso

end Surface.BirmanHilden
