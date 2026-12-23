import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Function
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Smoothing

/-!
# Changes of a state near a set of crossings

Two states may differ only in how their components run through a fixed set of crossings, each
visit of the first being replaced by a short stretch of visits of the second. Smoothing the other
crossings keeps this relation, so the skein function takes the same value on both states as soon
as it does so on one pattern for each pair of states related in this way.
-/

namespace Canon

namespace SkeinState

variable {X : Type*}

/-- The state `σ'` is `σ` with every visit `a` replaced by the stretch `φ a`, which starts at
`h a`; visits at crossings outside `P` are left alone. -/
structure IsReroute (σ σ' : Equiv.Perm (X × Bool)) (P : Finset X)
    (φ : X × Bool → List (X × Bool)) (h : X × Bool → X × Bool) : Prop where
  isPath : ∀ a, IsPath σ' (h a) (φ a) (h (σ a))
  eq_of_notMem : ∀ a : X × Bool, a.1 ∉ P → φ a = [a] ∧ h a = a
  fst_mem : ∀ a : X × Bool, a.1 ∈ P → ∀ b ∈ φ a, b.1 ∈ P
  nodup : ∀ a, (φ a).Nodup
  eq_of_mem : ∀ a a' b, b ∈ φ a → b ∈ φ a' → a = a'
  cover : ∀ b, ∃ a, b ∈ φ a
  ne_nil : ∀ a, φ a ≠ [] ∨ φ (σ a) ≠ [] ∨ φ (σ (σ a)) ≠ []

variable {σ σ' : Equiv.Perm (X × Bool)} {P : Finset X} {φ : X × Bool → List (X × Bool)}
  {h : X × Bool → X × Bool}

/-- A renaming of the visits at crossings in `P`. -/
lemma IsReroute.of_conj (π : Equiv.Perm (X × Bool))
    (hfix : ∀ a : X × Bool, a.1 ∉ P → π a = a) (hconj : ∀ a, σ' (π a) = π (σ a)) :
    IsReroute σ σ' P (fun a => [π a]) π where
  isPath a := ⟨rfl, hconj a⟩
  eq_of_notMem a ha := by simp [hfix a ha]
  fst_mem a ha b hb := by
    obtain rfl : b = π a := by simpa using hb
    by_contra hc
    exact hc (by rwa [π.injective (hfix _ hc)])
  nodup a := by simp
  eq_of_mem a a' b hb hb' := π.injective (by simp_all)
  cover b := ⟨π.symm b, by simp⟩
  ne_nil a := Or.inl (by simp)

/-- A reroute carries paths to paths. -/
lemma IsReroute.isPath_flatMap (hre : IsReroute σ σ' P φ h) {l : List (X × Bool)}
    {v w : X × Bool} (hl : IsPath σ v l w) : IsPath σ' (h v) (l.flatMap φ) (h w) := by
  induction l generalizing v with
  | nil => exact congrArg h hl
  | cons a l ih =>
    obtain ⟨rfl, hl⟩ := hl
    rw [List.flatMap_cons]
    exact (hre.isPath a).append (ih hl)

/-- A reroute carries blocks to blocks. -/
lemma IsReroute.isBlock_flatMap (hre : IsReroute σ σ' P φ h) {b : List (X × Bool)}
    (hb : IsBlock σ b) : IsBlock σ' (b.flatMap φ) := by
  refine ⟨fun he => ?_, let ⟨v, hv⟩ := hb.2; ⟨h v, hre.isPath_flatMap hv⟩⟩
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hb.1
  rw [List.flatMap_eq_nil_iff] at he
  rcases hre.ne_nil a with h₀ | h₀ | h₀
  · exact h₀ (he a ha)
  · exact h₀ (he _ (hb.apply_mem_iff.2 ha))
  · exact h₀ (he _ (hb.apply_mem_iff.2 (hb.apply_mem_iff.2 ha)))

/-- Replacing the visits in each block and flattening is the same as replacing them in the flattened
list. -/
lemma IsReroute.flatten_map_flatMap (ts : List (List (X × Bool))) :
    (ts.map (List.flatMap φ)).flatten = ts.flatten.flatMap φ := by
  induction ts with
  | nil => simp
  | cons b ts ih => simp [ih]

/-- A reroute carries traversals to traversals. -/
lemma IsReroute.isTraversal (hre : IsReroute σ σ' P φ h) {ts : List (List (X × Bool))}
    (hts : IsTraversal σ ts) : IsTraversal σ' (ts.map (List.flatMap φ)) := by
  refine ⟨fun b hb => ?_, ?_, fun b => ?_⟩
  · obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
    exact hre.isBlock_flatMap (hts.isBlock b₀ hb₀)
  · rw [IsReroute.flatten_map_flatMap, List.nodup_flatMap]
    exact ⟨fun a _ => hre.nodup a,
      List.Pairwise.imp (fun hne b hb hb' => hne (hre.eq_of_mem _ _ b hb hb')) hts.nodup⟩
  · obtain ⟨a, ha⟩ := hre.cover b
    rw [IsReroute.flatten_map_flatMap]
    exact List.mem_flatMap.2 ⟨a, hts.complete a, ha⟩

variable [Finite X]

/-- A reroute keeps the number of components. -/
lemma IsReroute.numCycles_eq (hre : IsReroute σ σ' P φ h) : numCycles σ' = numCycles σ := by
  obtain ⟨ts, hts⟩ := exists_isTraversal σ
  rw [← hts.length_eq, ← (hre.isTraversal hts).length_eq, List.length_map]

variable [DecidableEq X]

omit [Finite X] in
/-- Smoothing outside `P` preserves a reroute. -/
lemma IsReroute.smooth (hre : IsReroute σ σ' P φ h) {x : X} (hx : x ∉ P) :
    IsReroute (smoothPerm σ x) (smoothPerm σ' x) P φ h where
  isPath a := by
    rcases eq_or_ne a.1 x with hax | hne
    · obtain ⟨y, c⟩ := a
      obtain rfl : y = x := hax
      obtain ⟨e, e'⟩ := hre.eq_of_notMem (y, c) hx
      obtain ⟨d, d'⟩ := hre.eq_of_notMem (y, !c) hx
      have := hre.isPath (y, !c)
      rw [d, d'] at this
      rw [e, e']
      exact ⟨rfl, by simpa [smoothPerm_apply_visit, IsPath] using this.2⟩
    · rw [smoothPerm_apply_of_ne hne]
      refine (hre.isPath a).congr fun b hb => smoothPerm_apply_of_ne ?_
      by_cases haP : a.1 ∈ P
      · exact fun e => hx (e ▸ hre.fst_mem a haP b hb)
      · rw [(hre.eq_of_notMem a haP).1, List.mem_singleton] at hb
        rwa [hb]
  eq_of_notMem := hre.eq_of_notMem
  fst_mem := hre.fst_mem
  nodup := hre.nodup
  eq_of_mem := hre.eq_of_mem
  cover := hre.cover
  ne_nil a := by
    have key : ∀ b : X × Bool, φ b = [] → smoothPerm σ x b = σ b := fun b hb =>
      smoothPerm_apply_of_ne fun e => by
        have := (hre.eq_of_notMem b (fun hP => hx (e ▸ hP))).1
        simp [this] at hb
    by_cases ha : φ a = []
    · by_cases ha' : φ (σ a) = []
      · rw [key a ha, key _ ha']
        exact hre.ne_nil a
      · rw [key a ha]
        exact Or.inr (Or.inl ha')
    · exact Or.inl ha

variable {R : Type*} [CommRing R] {v : Rˣ} {z : R} {g : ℕ → R} {n : ℕ}
  {F : Equiv.Perm (X × Bool) → Finset X → (X → Bool) → R} {S : Finset X}

omit [Finite X] in
/-- It is enough to compare one pattern for every pair of states related in the same way. -/
lemma IsSkeinFunction.eq_of_isReroute (hF : IsSkeinFunction v z g n F)
    (hre : IsReroute σ σ' P φ h) (hS : IsFlat σ S) (hS' : IsFlat σ' S) (hn : S.card ≤ n)
    (o : X → Bool)
    (hbase : ∀ τ τ' T, IsReroute τ τ' P φ h → IsFlat τ T → IsFlat τ' T → T.card ≤ n →
      (∀ a : X × Bool, a.1 ∈ P → τ a = σ a) → (∀ x ∈ P, x ∈ T ↔ x ∈ S) →
      ∃ a : X → Bool, (∀ x ∈ T, x ∈ P → a x = o x) ∧ F τ T a = F τ' T a) :
    F σ S o = F σ' S o := by
  induction hk : S.card using Nat.strong_induction_on generalizing σ σ' S o with
  | _ k ih =>
    obtain ⟨a, ha, hFa⟩ := hbase σ σ' S hre hS hS' hn (fun _ _ => rfl) fun _ _ => Iff.rfl
    refine eq_of_solvesSkein (U := S) (M := S \ P) Finset.sdiff_subset (hF.skein σ S hS hn)
      (hF.skein σ' S hS' hn) (hF.dependsOn σ S hS hn) (hF.dependsOn σ' S hS' hn) (o := a)
      (fun x hx p hp _ => ?_) hFa fun y hy hyM => ?_
    · obtain ⟨hxS, hxP⟩ := Finset.mem_sdiff.1 hx
      simp only [smoothTerm]
      congr 1
      refine ih _ (hk ▸ Finset.card_erase_lt_of_mem hxS) (hre.smooth hxP) (hS.smooth hxS)
        (hS'.smooth hxS) (Finset.card_erase_le.trans hn) p (fun τ τ' T hτ hT hT' hTn hag hmem => ?_)
        rfl
      have hmem' : ∀ y ∈ P, y ∈ T ↔ y ∈ S := fun y hy => (hmem y hy).trans
        ⟨Finset.mem_of_mem_erase, fun hyS => Finset.mem_erase.2 ⟨fun e => hxP (e ▸ hy), hyS⟩⟩
      obtain ⟨a', ha', hFa'⟩ := hbase τ τ' T hτ hT hT' hTn
        (fun b hb => (hag b hb).trans (smoothPerm_apply_of_ne fun e => hxP (e ▸ hb))) hmem'
      refine ⟨a', fun y hy hyP => (ha' y hy hyP).trans ?_, hFa'⟩
      have hyS : y ∈ S := (hmem' y hyP).1 hy
      rw [hp y hyS fun hM => (Finset.mem_sdiff.1 hM).2 hyP, ha y hyS hyP]
    · have hyP : y ∈ P := by simpa [hy] using hyM
      exact (ha y hy hyP).symm

end SkeinState

end Canon
