/-
Block shifts, separating twists and bounding pair maps as automorphisms fixing the surface word.
-/
import Canon.Lemmas.GroupTheory.SurfaceWordAutomorphisms

/-!
# Maps supported on consecutive handles

In the free group on `a i`, `b i`, `i < g`, write `seg p q` for the product of the commutators
`[a i, b i]`, `p ≤ i < q`.  This file gives elements of the stabiliser of `seg 0 g` by their
images of the generators: the twist about the circle round the handles `p, …, q - 1`, the
bounding pair map whose circles bound those handles `p, …, h - 1` and pass through the handle
`h`, the exchange of two neighbouring blocks of handles, and some changes of basis on few handles.

Handles are numbered by natural numbers; those from `g` on are trivial.
-/

open scoped commutatorElement

noncomputable section

namespace StableMappingClass.Torelli

open Surface.Johnson (wordStabilizer genA genB)

/-- The free group on the generators of `g` handles. -/
abbrev HandleFree (g : ℕ) := FreeGroup (Fin g ⊕ Fin g)

variable {g : ℕ}

/-- The first generator of the handle `i`, trivial for `g ≤ i`. -/
def handleA (g i : ℕ) : HandleFree g := if h : i < g then genA ⟨i, h⟩ else 1

/-- The second generator of the handle `i`, trivial for `g ≤ i`. -/
def handleB (g i : ℕ) : HandleFree g := if h : i < g then genB ⟨i, h⟩ else 1

/-- Within the genus `handleA` is a generator. -/
theorem handleA_coe (k : Fin g) : handleA g k = genA k := dif_pos k.2

/-- Within the genus `handleB` is a generator. -/
theorem handleB_coe (k : Fin g) : handleB g k = genB k := dif_pos k.2

/-- Beyond the genus `handleA` is trivial. -/
theorem handleA_of_le {k : ℕ} (h : g ≤ k) : handleA g k = 1 := dif_neg h.not_gt

/-- Beyond the genus `handleB` is trivial. -/
theorem handleB_of_le {k : ℕ} (h : g ≤ k) : handleB g k = 1 := dif_neg h.not_gt

/-- The boundary word of the handles `p, …, q - 1`. -/
def seg (g p q : ℕ) : HandleFree g :=
  ((List.range' p (q - p)).map fun i => ⁅handleA g i, handleB g i⁆).prod

/-- The word of an empty block is trivial. -/
theorem seg_of_le {p q : ℕ} (h : q ≤ p) : seg g p q = 1 := by
  simp [seg, Nat.sub_eq_zero_of_le h]

/-- The word of one handle is its commutator. -/
theorem seg_single (h : ℕ) : seg g h (h + 1) = ⁅handleA g h, handleB g h⁆ := by
  simp [seg]

/-- The word of a block with one more handle. -/
theorem seg_succ {p q : ℕ} (h : p ≤ q) :
    seg g p (q + 1) = seg g p q * ⁅handleA g q, handleB g q⁆ := by
  rw [seg, seg, show q + 1 - p = (q - p) + 1 by omega, List.range'_1_concat,
    show p + (q - p) = q by omega]
  simp

/-- The word of two adjacent blocks is the product of their words. -/
theorem seg_trans {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r) :
    seg g p q * seg g q r = seg g p r := by
  induction r, hqr using Nat.le_induction with
  | base => rw [seg_of_le le_rfl, mul_one]
  | succ r hr ih => rw [seg_succ hr, seg_succ (hpq.trans hr), ← ih, mul_assoc]

/-- The word of all handles is the surface relator. -/
theorem seg_zero_eq (g : ℕ) : seg g 0 g = Surface.surfaceRelator g := by
  rw [seg, Surface.surfaceRelator, Nat.sub_zero]
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  have hi : i < g := by simpa using h₁
  simp [handleA, handleB, hi, commutatorElement_def]

/-- A homomorphism that carries the handles of a block to those of another of the same length, all
conjugated by one element, does so to the words of the blocks. -/
theorem map_seg {G : Type*} [FunLike G (HandleFree g) (HandleFree g)]
    [MonoidHomClass G (HandleFree g) (HandleFree g)] (φ : G) (u : HandleFree g) {p p' n : ℕ}
    (h : ∀ m < n, φ (handleA g (p + m)) = u * handleA g (p' + m) * u⁻¹ ∧
      φ (handleB g (p + m)) = u * handleB g (p' + m) * u⁻¹) :
    φ (seg g p (p + n)) = u * seg g p' (p' + n) * u⁻¹ := by
  induction n with
  | zero => simp [seg_of_le]
  | succ n ih =>
    obtain ⟨hA, hB⟩ := h n (Nat.lt_succ_self n)
    rw [← Nat.add_assoc, ← Nat.add_assoc, seg_succ (by omega), seg_succ (by omega), map_mul,
      ih fun m hm => h m (Nat.lt_succ_of_lt hm), map_commutatorElement, hA, hB,
      ← conjugate_commutatorElement]
    group

/-- A homomorphism that conjugates every handle of a block by one element conjugates its word. -/
theorem map_seg_conj {G : Type*} [FunLike G (HandleFree g) (HandleFree g)]
    [MonoidHomClass G (HandleFree g) (HandleFree g)] (φ : G) (u : HandleFree g) {p q : ℕ}
    (h : ∀ i, p ≤ i → i < q → φ (handleA g i) = u * handleA g i * u⁻¹ ∧
      φ (handleB g i) = u * handleB g i * u⁻¹) :
    φ (seg g p q) = u * seg g p q * u⁻¹ := by
  rcases le_total q p with hpq | hpq
  · simp [seg_of_le hpq]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hpq
    exact map_seg φ u fun m hm => h (p + m) (Nat.le_add_right p m) (by omega)

/-- A homomorphism that fixes every handle of a block fixes its word. -/
theorem map_seg_self {G : Type*} [FunLike G (HandleFree g) (HandleFree g)]
    [MonoidHomClass G (HandleFree g) (HandleFree g)] (φ : G) {p q : ℕ}
    (h : ∀ i, p ≤ i → i < q → φ (handleA g i) = handleA g i ∧ φ (handleB g i) = handleB g i) :
    φ (seg g p q) = seg g p q := by
  simpa using map_seg_conj φ 1 fun i h₁ h₂ => by simpa using h i h₁ h₂

/-- The endomorphism with given images of the generators of each handle. -/
def endoOfImages (fA fB : ℕ → HandleFree g) : HandleFree g →* HandleFree g :=
  FreeGroup.lift (Sum.elim (fun i : Fin g => fA i) fun i : Fin g => fB i)

/-- Evaluation of the endomorphism on a first generator. -/
@[simp] theorem endoOfImages_handleA (fA fB : ℕ → HandleFree g) {i : ℕ} (hi : i < g) :
    endoOfImages fA fB (handleA g i) = fA i := by
  simp [endoOfImages, handleA, hi]

/-- Evaluation of the endomorphism on a second generator. -/
@[simp] theorem endoOfImages_handleB (fA fB : ℕ → HandleFree g) {i : ℕ} (hi : i < g) :
    endoOfImages fA fB (handleB g i) = fB i := by
  simp [endoOfImages, handleB, hi]

/-- The automorphism with given images of the generators and given images for its inverse. -/
def autOfHandles (fA fB gA gB : ℕ → HandleFree g)
    (h : ∀ i < g, endoOfImages gA gB (fA i) = handleA g i ∧
      endoOfImages gA gB (fB i) = handleB g i)
    (h' : ∀ i < g, endoOfImages fA fB (gA i) = handleA g i ∧
      endoOfImages fA fB (gB i) = handleB g i) : MulAut (HandleFree g) :=
  Surface.Johnson.autOfImages (Sum.elim (fun i : Fin g => fA i) fun i : Fin g => fB i)
    (Sum.elim (fun i : Fin g => gA i) fun i : Fin g => gB i)
    (fun x => by
      rcases x with x | x
      · exact (h x x.isLt).1.trans (dif_pos x.isLt)
      · exact (h x x.isLt).2.trans (dif_pos x.isLt))
    (fun x => by
      rcases x with x | x
      · exact (h' x x.isLt).1.trans (dif_pos x.isLt)
      · exact (h' x x.isLt).2.trans (dif_pos x.isLt))

/-- Two elements of the stabiliser that agree on each handle are equal. -/
theorem ext_handles {α β : wordStabilizer g}
    (h : ∀ i < g, (α : MulAut (HandleFree g)) (handleA g i) =
        (β : MulAut (HandleFree g)) (handleA g i) ∧
      (α : MulAut (HandleFree g)) (handleB g i) = (β : MulAut (HandleFree g)) (handleB g i)) :
    α = β := by
  refine Subtype.ext (MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun x => ?_))
  rcases x with x | x
  · simpa [handleA] using (h x x.isLt).1
  · simpa [handleB] using (h x x.isLt).2

/-- An automorphism that changes only a block of handles and fixes its word fixes the surface
word. -/
theorem mem_wordStabilizer_of_block {α : MulAut (HandleFree g)} {p q : ℕ} (hpq : p ≤ q)
    (hq : q ≤ g)
    (hout : ∀ i < g, i < p ∨ q ≤ i →
      α (handleA g i) = handleA g i ∧ α (handleB g i) = handleB g i)
    (hblock : α (seg g p q) = seg g p q) : α ∈ wordStabilizer g := by
  rw [MulAction.mem_stabilizer_iff, MulAut.smul_def, ← seg_zero_eq,
    ← seg_trans (Nat.zero_le q) hq, ← seg_trans (Nat.zero_le p) hpq, map_mul, map_mul, hblock,
    map_seg_self α fun i _ hi => hout i (by omega) (Or.inl hi),
    map_seg_self α fun i hi hig => hout i hig (Or.inr hi)]

/-! ### Maps supported on a block -/

/-- The images `f` on the block `p, …, q - 1` and `x` elsewhere. -/
def blockImage (p q : ℕ) (f x : ℕ → HandleFree g) (i : ℕ) : HandleFree g :=
  if p ≤ i ∧ i < q then f i else x i

/-- The endomorphism with given images on a block that fixes the other handles. -/
def blockEndo (p q : ℕ) (fA fB : ℕ → HandleFree g) : HandleFree g →* HandleFree g :=
  endoOfImages (blockImage p q fA (handleA g)) (blockImage p q fB (handleB g))

/-- The endomorphism on a handle of the block. -/
theorem blockEndo_mem {p q : ℕ} (fA fB : ℕ → HandleFree g) {i : ℕ} (hi : i < g) (h₁ : p ≤ i)
    (h₂ : i < q) :
    blockEndo p q fA fB (handleA g i) = fA i ∧ blockEndo p q fA fB (handleB g i) = fB i := by
  simp [blockEndo, blockImage, hi, h₁, h₂]

/-- The endomorphism fixes a handle outside the block. -/
theorem blockEndo_out {p q : ℕ} (fA fB : ℕ → HandleFree g) {i : ℕ} (hi : i < g)
    (h : i < p ∨ q ≤ i) :
    blockEndo p q fA fB (handleA g i) = handleA g i ∧
      blockEndo p q fA fB (handleB g i) = handleB g i := by
  have : ¬(p ≤ i ∧ i < q) := by omega
  simp [blockEndo, blockImage, hi, this]

private theorem blockEndo_comp_images {p q : ℕ} {fA fB gA gB : ℕ → HandleFree g}
    (h : ∀ i, p ≤ i → i < q → blockEndo p q gA gB (fA i) = handleA g i ∧
      blockEndo p q gA gB (fB i) = handleB g i) (i : ℕ) (hi : i < g) :
    blockEndo p q gA gB (blockImage p q fA (handleA g) i) = handleA g i ∧
      blockEndo p q gA gB (blockImage p q fB (handleB g) i) = handleB g i := by
  unfold blockImage
  split_ifs with hm
  · exact h i hm.1 hm.2
  · exact blockEndo_out gA gB hi (by omega)

/-- The element of the stabiliser with given images on a block, and given images for its inverse,
that keeps the word of the block and fixes the other handles. -/
def blockMap (p q : ℕ) (hq : q ≤ g) (fA fB gA gB : ℕ → HandleFree g)
    (h : ∀ i, p ≤ i → i < q → blockEndo p q gA gB (fA i) = handleA g i ∧
      blockEndo p q gA gB (fB i) = handleB g i)
    (h' : ∀ i, p ≤ i → i < q → blockEndo p q fA fB (gA i) = handleA g i ∧
      blockEndo p q fA fB (gB i) = handleB g i)
    (hseg : blockEndo p q fA fB (seg g p q) = seg g p q) : wordStabilizer g :=
  ⟨autOfHandles _ _ _ _ (blockEndo_comp_images h) (blockEndo_comp_images h'), by
    rcases le_total p q with hpq | hpq
    · exact mem_wordStabilizer_of_block hpq hq (fun i hi ho => blockEndo_out fA fB hi ho) hseg
    · exact mem_wordStabilizer_of_block (p := 0) (q := 0) le_rfl (Nat.zero_le g)
        (fun i hi _ => blockEndo_out fA fB hi (by omega)) (by simp [seg_of_le])⟩

section BlockMap

variable {p q : ℕ} {hq : q ≤ g} {fA fB gA gB : ℕ → HandleFree g} {h h' hseg}

/-- The map is given by the endomorphism of its images. -/
theorem blockMap_apply (x : HandleFree g) :
    (blockMap p q hq fA fB gA gB h h' hseg : MulAut (HandleFree g)) x =
      blockEndo p q fA fB x := rfl

/-- The map and its inverse on a handle of the block. -/
theorem blockMap_mem {i : ℕ} (h₁ : p ≤ i) (h₂ : i < q) :
    ((blockMap p q hq fA fB gA gB h h' hseg : MulAut (HandleFree g)) (handleA g i) = fA i ∧
      (blockMap p q hq fA fB gA gB h h' hseg : MulAut (HandleFree g)) (handleB g i) = fB i) ∧
    ((blockMap p q hq fA fB gA gB h h' hseg : MulAut (HandleFree g))⁻¹ (handleA g i) = gA i ∧
      (blockMap p q hq fA fB gA gB h h' hseg : MulAut (HandleFree g))⁻¹ (handleB g i) = gB i) :=
  ⟨blockEndo_mem fA fB (h₂.trans_le hq) h₁ h₂, blockEndo_mem gA gB (h₂.trans_le hq) h₁ h₂⟩

/-- The map and its inverse fix a handle outside the block. -/
theorem blockMap_out {i : ℕ} (hi : i < g) (ho : i < p ∨ q ≤ i) :
    ((blockMap p q hq fA fB gA gB h h' hseg : MulAut (HandleFree g)) (handleA g i) = handleA g i ∧
      (blockMap p q hq fA fB gA gB h h' hseg : MulAut (HandleFree g)) (handleB g i) =
        handleB g i) ∧
    ((blockMap p q hq fA fB gA gB h h' hseg : MulAut (HandleFree g))⁻¹ (handleA g i) =
        handleA g i ∧
      (blockMap p q hq fA fB gA gB h h' hseg : MulAut (HandleFree g))⁻¹ (handleB g i) =
        handleB g i) :=
  ⟨blockEndo_out fA fB hi ho, blockEndo_out gA gB hi ho⟩

/-- The map and its inverse fix the word of the block. -/
theorem blockMap_seg :
    (blockMap p q hq fA fB gA gB h h' hseg : MulAut (HandleFree g)) (seg g p q) = seg g p q ∧
      (blockMap p q hq fA fB gA gB h h' hseg : MulAut (HandleFree g))⁻¹ (seg g p q) =
        seg g p q := by
  refine ⟨hseg, ?_⟩
  nth_rw 1 [← hseg]
  rw [← blockMap_apply (hq := hq) (gA := gA) (gB := gB) (h := h) (h' := h') (hseg := hseg),
    MulAut.inv_apply_self]

end BlockMap

/-! ### The maps -/

private theorem sepTwist_seg {p q : ℕ} (hq : q ≤ g) :
    blockEndo p q (fun i => seg g p q * handleA g i * (seg g p q)⁻¹)
        (fun i => seg g p q * handleB g i * (seg g p q)⁻¹) (seg g p q) = seg g p q ∧
      blockEndo p q (fun i => (seg g p q)⁻¹ * handleA g i * seg g p q)
        (fun i => (seg g p q)⁻¹ * handleB g i * seg g p q) (seg g p q) = seg g p q :=
  ⟨(map_seg_conj _ (seg g p q) fun _ h₁ h₂ => blockEndo_mem _ _ (h₂.trans_le hq) h₁ h₂).trans
      (mul_inv_cancel_right _ _),
    (map_seg_conj _ (seg g p q)⁻¹ fun _ h₁ h₂ => by
      rw [inv_inv]; exact blockEndo_mem _ _ (h₂.trans_le hq) h₁ h₂).trans (by group)⟩

/-- The twist about the circle round the handles `p, …, q - 1`: it conjugates them by their
boundary word. -/
def sepTwist (p q : ℕ) (hq : q ≤ g) : wordStabilizer g :=
  blockMap p q hq (fun i => seg g p q * handleA g i * (seg g p q)⁻¹)
    (fun i => seg g p q * handleB g i * (seg g p q)⁻¹)
    (fun i => (seg g p q)⁻¹ * handleA g i * seg g p q)
    (fun i => (seg g p q)⁻¹ * handleB g i * seg g p q)
    (fun i h₁ h₂ => by
      have hi : i < g := by omega
      constructor <;> rw [map_mul, map_mul, map_inv, (sepTwist_seg hq).2] <;>
        simp [blockEndo_mem _ _ hi h₁ h₂, mul_assoc])
    (fun i h₁ h₂ => by
      have hi : i < g := by omega
      constructor <;> rw [map_mul, map_mul, map_inv, (sepTwist_seg hq).1] <;>
        simp [blockEndo_mem _ _ hi h₁ h₂, mul_assoc])
    (sepTwist_seg hq).1

/-- The word `c a b a⁻¹` in the pivot handle `h`, where `c` is the word of `p, …, h - 1`. -/
def pivotWord (g p h : ℕ) : HandleFree g :=
  seg g p h * (handleA g h * handleB g h * (handleA g h)⁻¹)

private theorem pivotWord_fixed {p h : ℕ} (hph : p ≤ h) {φ : HandleFree g →* HandleFree g}
    (hc : φ (seg g p h) = pivotWord g p h * seg g p h * (pivotWord g p h)⁻¹)
    (ha : φ (handleA g h) = seg g p h * handleA g h) (hb : φ (handleB g h) = handleB g h) :
    φ (pivotWord g p h) = pivotWord g p h ∧
      φ (seg g p (h + 1)) = seg g p (h + 1) := by
  constructor
  · simp only [pivotWord, map_mul, map_inv, hc, ha, hb]
    group
  · rw [seg_succ hph, map_mul, map_commutatorElement, hc, ha, hb]
    simp only [pivotWord, commutatorElement_def]
    group

private theorem pivotWord_fixed_inv {p h : ℕ} {φ : HandleFree g →* HandleFree g}
    (hc : φ (seg g p h) = (pivotWord g p h)⁻¹ * seg g p h * pivotWord g p h)
    (ha : φ (handleA g h) =
      (pivotWord g p h)⁻¹ * (seg g p h)⁻¹ * pivotWord g p h * handleA g h)
    (hb : φ (handleB g h) = handleB g h) :
    φ (pivotWord g p h) = pivotWord g p h := by
  simp only [pivotWord, map_mul, map_inv, hc, ha, hb]
  group

/-- The images of `a` in the block `p, …, h` under the bounding pair map. -/
def bpImageA (g p h i : ℕ) : HandleFree g :=
  if i < h then pivotWord g p h * handleA g i * (pivotWord g p h)⁻¹
  else seg g p h * handleA g i

/-- The images of `b` in the block `p, …, h` under the bounding pair map. -/
def bpImageB (g p h i : ℕ) : HandleFree g :=
  if i < h then pivotWord g p h * handleB g i * (pivotWord g p h)⁻¹ else handleB g i

/-- The images of `a` in the block `p, …, h` under the inverse of the bounding pair map. -/
def bpInvImageA (g p h i : ℕ) : HandleFree g :=
  if i < h then (pivotWord g p h)⁻¹ * handleA g i * pivotWord g p h
  else (pivotWord g p h)⁻¹ * (seg g p h)⁻¹ * pivotWord g p h * handleA g i

/-- The images of `b` in the block `p, …, h` under the inverse of the bounding pair map. -/
def bpInvImageB (g p h i : ℕ) : HandleFree g :=
  if i < h then (pivotWord g p h)⁻¹ * handleB g i * pivotWord g p h else handleB g i

private theorem bp_seg {p h : ℕ} (hph : p ≤ h) (hh : h < g) :
    (blockEndo p (h + 1) (bpImageA g p h) (bpImageB g p h) (pivotWord g p h) = pivotWord g p h ∧
      blockEndo p (h + 1) (bpImageA g p h) (bpImageB g p h) (seg g p (h + 1)) =
        seg g p (h + 1)) ∧
    (blockEndo p (h + 1) (bpImageA g p h) (bpImageB g p h) (seg g p h) =
        pivotWord g p h * seg g p h * (pivotWord g p h)⁻¹ ∧
      blockEndo p (h + 1) (bpInvImageA g p h) (bpInvImageB g p h) (seg g p h) =
        (pivotWord g p h)⁻¹ * seg g p h * pivotWord g p h ∧
      blockEndo p (h + 1) (bpInvImageA g p h) (bpInvImageB g p h) (pivotWord g p h) =
        pivotWord g p h) := by
  have e := fun fA fB => blockEndo_mem (p := p) (q := h + 1) fA fB hh hph (Nat.lt_succ_self h)
  have hc : blockEndo p (h + 1) (bpImageA g p h) (bpImageB g p h) (seg g p h) =
      pivotWord g p h * seg g p h * (pivotWord g p h)⁻¹ :=
    map_seg_conj _ _ fun i h₁ h₂ => by
      simp [blockEndo_mem (p := p) (q := h + 1) _ _ (h₂.trans hh) h₁ (by omega), bpImageA,
        bpImageB, h₂]
  have hc' : blockEndo p (h + 1) (bpInvImageA g p h) (bpInvImageB g p h) (seg g p h) =
      (pivotWord g p h)⁻¹ * seg g p h * pivotWord g p h :=
    (map_seg_conj _ (pivotWord g p h)⁻¹ fun i h₁ h₂ => by
      simp [blockEndo_mem (p := p) (q := h + 1) _ _ (h₂.trans hh) h₁ (by omega), bpInvImageA,
        bpInvImageB, h₂]).trans (by rw [inv_inv])
  exact ⟨pivotWord_fixed hph hc (by simp [e, bpImageA]) (by simp [e, bpImageB]), hc, hc',
    pivotWord_fixed_inv hc' (by simp [e, bpInvImageA]) (by simp [e, bpInvImageB])⟩

/-- The bounding pair map with the handles `p, …, h - 1` between its circles: it conjugates these
by `c a b a⁻¹`, where `c` is their word, and multiplies `a` of the handle `h` by `c`. -/
def bpMap (p h : ℕ) (hh : h < g) : wordStabilizer g :=
  blockMap p (h + 1) hh (bpImageA g p h) (bpImageB g p h) (bpInvImageA g p h) (bpInvImageB g p h)
    (fun i h₁ h₂ => by
      obtain ⟨-, -, hc', hw'⟩ := bp_seg (p := p) (h := h) (by omega) hh
      obtain ⟨e₁, e₂⟩ := blockEndo_mem (p := p) (q := h + 1) (bpInvImageA g p h)
        (bpInvImageB g p h) (show i < g by omega) h₁ h₂
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 h₂) with rfl | h₃
      · simp [bpImageA, bpImageB, bpInvImageA, bpInvImageB, hc', e₁, e₂, mul_assoc]
      · simp [bpImageA, bpImageB, bpInvImageA, bpInvImageB, h₃, hw', e₁, e₂, mul_assoc])
    (fun i h₁ h₂ => by
      obtain ⟨⟨hw, -⟩, hc, -⟩ := bp_seg (p := p) (h := h) (by omega) hh
      obtain ⟨e₁, e₂⟩ := blockEndo_mem (p := p) (q := h + 1) (bpImageA g p h)
        (bpImageB g p h) (show i < g by omega) h₁ h₂
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 h₂) with rfl | h₃
      · simp [bpImageA, bpImageB, bpInvImageA, bpInvImageB, hw, hc, e₁, e₂, mul_assoc]
      · simp [bpImageA, bpImageB, bpInvImageA, bpInvImageB, h₃, hw, e₁, e₂, mul_assoc])
    (by
      rcases le_or_gt p h with hph | hph
      · exact (bp_seg hph hh).1.2
      · simp [seg_of_le (show h + 1 ≤ p by omega)])

/-- The images of the first `k` and the last `j` handles of a block under their exchange. -/
def rotImage (g o k j : ℕ) (x : ℕ → HandleFree g) (i : ℕ) : HandleFree g :=
  if i < o + k then x (i + j)
  else (seg g (o + j) (o + j + k))⁻¹ * x (i - k) * seg g (o + j) (o + j + k)

/-- The images under the inverse exchange. -/
def rotInvImage (g o k j : ℕ) (x : ℕ → HandleFree g) (i : ℕ) : HandleFree g :=
  if i < o + j then seg g o (o + k) * x (i + k) * (seg g o (o + k))⁻¹ else x (i - j)

private theorem rot_seg {o k j : ℕ} (hq : o + k + j ≤ g) :
    (blockEndo o (o + k + j) (rotImage g o k j (handleA g)) (rotImage g o k j (handleB g))
        (seg g o (o + k)) = seg g (o + j) (o + j + k) ∧
      blockEndo o (o + k + j) (rotImage g o k j (handleA g)) (rotImage g o k j (handleB g))
        (seg g o (o + k + j)) = seg g o (o + k + j)) ∧
    blockEndo o (o + k + j) (rotInvImage g o k j (handleA g)) (rotInvImage g o k j (handleB g))
        (seg g (o + j) (o + j + k)) = seg g o (o + k) := by
  have h1 : blockEndo o (o + k + j) (rotImage g o k j (handleA g)) (rotImage g o k j (handleB g))
      (seg g o (o + k)) = seg g (o + j) (o + j + k) :=
    (map_seg (p' := o + j) _ 1 fun m hm => by
      simp [blockEndo_mem (p := o) (q := o + k + j) _ _ (show o + m < g by omega) (by omega)
        (by omega), rotImage, show o + m < o + k by omega,
        show o + m + j = o + j + m by omega]).trans (by simp)
  refine ⟨⟨h1, ?_⟩, (map_seg (p' := o) _ 1 fun m hm => by
      simp [blockEndo_mem (p := o) (q := o + k + j) _ _ (show o + j + m < g by omega) (by omega)
        (by omega), rotInvImage, show o + j + m - j = o + m by omega]).trans (by simp)⟩
  have h2 : blockEndo o (o + k + j) (rotImage g o k j (handleA g)) (rotImage g o k j (handleB g))
      (seg g (o + k) (o + k + j)) =
        (seg g (o + j) (o + j + k))⁻¹ * seg g o (o + j) * seg g (o + j) (o + j + k) :=
    (map_seg (p' := o) _ (seg g (o + j) (o + j + k))⁻¹ fun m hm => by
      simp [blockEndo_mem (p := o) (q := o + k + j) _ _ (show o + k + m < g by omega) (by omega)
        (by omega), rotImage, show o + k + m - k = o + m by omega]).trans (by rw [inv_inv])
  rw [← seg_trans (g := g) (Nat.le_add_right o k) (Nat.le_add_right _ j), map_mul, h1, h2,
    mul_assoc _ (seg g o (o + j)), mul_inv_cancel_left, seg_trans (by omega) (by omega),
    seg_trans (by omega) (by omega), show o + j + k = o + k + j by omega]

/-- The exchange of the blocks `o, …, o + k - 1` and the next `j` handles: the first moves up by
`j`, the second down by `k`, conjugated. -/
def rot (o k j : ℕ) (hq : o + k + j ≤ g) : wordStabilizer g :=
  blockMap o (o + k + j) hq (rotImage g o k j (handleA g)) (rotImage g o k j (handleB g))
    (rotInvImage g o k j (handleA g)) (rotInvImage g o k j (handleB g))
    (fun i h₁ h₂ => by
      rcases lt_or_ge i (o + k) with h₃ | h₃
      · simp [rotImage, h₃, blockEndo_mem (p := o) (q := o + k + j) _ _
          (show i + j < g by omega) (by omega) (by omega), rotInvImage, show ¬(i < o) by omega]
      · simp [rotImage, h₃.not_gt, blockEndo_mem (p := o) (q := o + k + j) _ _
          (show i - k < g by omega) (by omega) (by omega), rotInvImage,
          show i - k < o + j by omega, Nat.sub_add_cancel (show k ≤ i by omega), (rot_seg hq).2,
          mul_assoc])
    (fun i h₁ h₂ => by
      rcases lt_or_ge i (o + j) with h₃ | h₃
      · simp [rotInvImage, h₃, blockEndo_mem (p := o) (q := o + k + j) _ _
          (show i + k < g by omega) (by omega) (by omega), rotImage,
          show ¬(i + k < o + k) by omega, (rot_seg hq).1.1, mul_assoc]
      · simp [rotInvImage, h₃.not_gt, blockEndo_mem (p := o) (q := o + k + j) _ _
          (show i - j < g by omega) (by omega) (by omega), rotImage,
          show i - j < o + k by omega, Nat.sub_add_cancel (show j ≤ i by omega)])
    (rot_seg hq).1.2

/-! ### Values of the maps -/

/-- The twist and its inverse on a handle of their block. -/
theorem sepTwist_mem {p q : ℕ} {hq : q ≤ g} {i : ℕ} (h₁ : p ≤ i) (h₂ : i < q) :
    ((sepTwist p q hq : MulAut (HandleFree g)) (handleA g i) =
        seg g p q * handleA g i * (seg g p q)⁻¹ ∧
      (sepTwist p q hq : MulAut (HandleFree g)) (handleB g i) =
        seg g p q * handleB g i * (seg g p q)⁻¹) ∧
    ((sepTwist p q hq : MulAut (HandleFree g))⁻¹ (handleA g i) =
        (seg g p q)⁻¹ * handleA g i * seg g p q ∧
      (sepTwist p q hq : MulAut (HandleFree g))⁻¹ (handleB g i) =
        (seg g p q)⁻¹ * handleB g i * seg g p q) :=
  blockMap_mem h₁ h₂

/-- The bounding pair map and its inverse on a handle between the circles. -/
theorem bpMap_mem {p h : ℕ} {hh : h < g} {i : ℕ} (h₁ : p ≤ i) (h₂ : i < h) :
    ((bpMap p h hh : MulAut (HandleFree g)) (handleA g i) =
        pivotWord g p h * handleA g i * (pivotWord g p h)⁻¹ ∧
      (bpMap p h hh : MulAut (HandleFree g)) (handleB g i) =
        pivotWord g p h * handleB g i * (pivotWord g p h)⁻¹) ∧
    ((bpMap p h hh : MulAut (HandleFree g))⁻¹ (handleA g i) =
        (pivotWord g p h)⁻¹ * handleA g i * pivotWord g p h ∧
      (bpMap p h hh : MulAut (HandleFree g))⁻¹ (handleB g i) =
        (pivotWord g p h)⁻¹ * handleB g i * pivotWord g p h) := by
  obtain ⟨⟨e₁, e₂⟩, e₃, e₄⟩ : _ ∧ _ := blockMap_mem (p := p) (q := h + 1) (hq := hh)
    (fA := bpImageA g p h) (fB := bpImageB g p h) (gA := bpInvImageA g p h)
    (gB := bpInvImageB g p h) h₁ (Nat.lt_succ_of_lt h₂)
  simp only [bpImageA, bpImageB, bpInvImageA, bpInvImageB, if_pos h₂] at e₁ e₂ e₃ e₄
  exact ⟨⟨e₁, e₂⟩, e₃, e₄⟩

/-- The bounding pair map and its inverse fix a handle outside their block. -/
theorem bpMap_out {p h : ℕ} {hh : h < g} {i : ℕ} (hi : i < g) (ho : i < p ∨ h < i) :
    ((bpMap p h hh : MulAut (HandleFree g)) (handleA g i) = handleA g i ∧
      (bpMap p h hh : MulAut (HandleFree g)) (handleB g i) = handleB g i) ∧
    ((bpMap p h hh : MulAut (HandleFree g))⁻¹ (handleA g i) = handleA g i ∧
      (bpMap p h hh : MulAut (HandleFree g))⁻¹ (handleB g i) = handleB g i) :=
  blockMap_out (p := p) (q := h + 1) hi ho

/-- The bounding pair map and its inverse on the pivot handle. -/
theorem bpMap_pivot {p h : ℕ} {hh : h < g} (hph : p ≤ h) :
    ((bpMap p h hh : MulAut (HandleFree g)) (handleA g h) = seg g p h * handleA g h ∧
      (bpMap p h hh : MulAut (HandleFree g)) (handleB g h) = handleB g h) ∧
    ((bpMap p h hh : MulAut (HandleFree g))⁻¹ (handleA g h) =
        (pivotWord g p h)⁻¹ * (seg g p h)⁻¹ * pivotWord g p h * handleA g h ∧
      (bpMap p h hh : MulAut (HandleFree g))⁻¹ (handleB g h) = handleB g h) := by
  obtain ⟨⟨e₁, e₂⟩, e₃, e₄⟩ : _ ∧ _ := blockMap_mem (p := p) (q := h + 1) (hq := hh)
    (fA := bpImageA g p h) (fB := bpImageB g p h) (gA := bpInvImageA g p h)
    (gB := bpInvImageB g p h) hph (Nat.lt_succ_self h)
  simp only [bpImageA, bpImageB, bpInvImageA, bpInvImageB, lt_irrefl, if_false] at e₁ e₂ e₃ e₄
  exact ⟨⟨e₁, e₂⟩, e₃, e₄⟩

/-- The bounding pair map and its inverse on the word of the handles between the circles. -/
theorem bpMap_seg {p h : ℕ} {hh : h < g} :
    (bpMap p h hh : MulAut (HandleFree g)) (seg g p h) =
        pivotWord g p h * seg g p h * (pivotWord g p h)⁻¹ ∧
      (bpMap p h hh : MulAut (HandleFree g))⁻¹ (seg g p h) =
        (pivotWord g p h)⁻¹ * seg g p h * pivotWord g p h :=
  ⟨map_seg_conj _ _ fun _ h₁ h₂ => (bpMap_mem h₁ h₂).1,
    (map_seg_conj _ (pivotWord g p h)⁻¹ fun _ h₁ h₂ => by
      rw [inv_inv]; exact (bpMap_mem h₁ h₂).2).trans (by rw [inv_inv])⟩

/-- The exchange of two blocks on a handle of the first. -/
theorem rot_mem_fst {o k j : ℕ} {hq : o + k + j ≤ g} {i : ℕ} (h₁ : o ≤ i) (h₂ : i < o + k) :
    (rot o k j hq : MulAut (HandleFree g)) (handleA g i) = handleA g (i + j) ∧
      (rot o k j hq : MulAut (HandleFree g)) (handleB g i) = handleB g (i + j) := by
  obtain ⟨e₁, e₂⟩ := (blockMap_mem (p := o) (q := o + k + j) (hq := hq)
    (fA := rotImage g o k j (handleA g)) (fB := rotImage g o k j (handleB g))
    (gA := rotInvImage g o k j (handleA g)) (gB := rotInvImage g o k j (handleB g)) h₁
    (by omega)).1
  simp only [rotImage, if_pos h₂] at e₁ e₂
  exact ⟨e₁, e₂⟩

/-- The exchange of two blocks on a handle of the second. -/
theorem rot_mem_snd {o k j : ℕ} {hq : o + k + j ≤ g} {i : ℕ} (h₁ : o + k ≤ i)
    (h₂ : i < o + k + j) :
    (rot o k j hq : MulAut (HandleFree g)) (handleA g i) =
        (seg g (o + j) (o + j + k))⁻¹ * handleA g (i - k) * seg g (o + j) (o + j + k) ∧
      (rot o k j hq : MulAut (HandleFree g)) (handleB g i) =
        (seg g (o + j) (o + j + k))⁻¹ * handleB g (i - k) * seg g (o + j) (o + j + k) := by
  obtain ⟨e₁, e₂⟩ := (blockMap_mem (p := o) (q := o + k + j) (hq := hq)
    (fA := rotImage g o k j (handleA g)) (fB := rotImage g o k j (handleB g))
    (gA := rotInvImage g o k j (handleA g)) (gB := rotInvImage g o k j (handleB g)) (by omega)
    h₂).1
  simp only [rotImage, if_neg h₁.not_gt] at e₁ e₂
  exact ⟨e₁, e₂⟩

/-- The inverse exchange of two blocks on a handle of the lower range. -/
theorem rot_inv_mem_fst {o k j : ℕ} {hq : o + k + j ≤ g} {i : ℕ} (h₁ : o ≤ i) (h₂ : i < o + j) :
    (rot o k j hq : MulAut (HandleFree g))⁻¹ (handleA g i) =
        seg g o (o + k) * handleA g (i + k) * (seg g o (o + k))⁻¹ ∧
      (rot o k j hq : MulAut (HandleFree g))⁻¹ (handleB g i) =
        seg g o (o + k) * handleB g (i + k) * (seg g o (o + k))⁻¹ := by
  obtain ⟨e₁, e₂⟩ := (blockMap_mem (p := o) (q := o + k + j) (hq := hq)
    (fA := rotImage g o k j (handleA g)) (fB := rotImage g o k j (handleB g))
    (gA := rotInvImage g o k j (handleA g)) (gB := rotInvImage g o k j (handleB g)) h₁
    (by omega)).2
  simp only [rotInvImage, if_pos h₂] at e₁ e₂
  exact ⟨e₁, e₂⟩

/-- The inverse exchange of two blocks on a handle of the upper range. -/
theorem rot_inv_mem_snd {o k j : ℕ} {hq : o + k + j ≤ g} {i : ℕ} (h₁ : o + j ≤ i)
    (h₂ : i < o + k + j) :
    (rot o k j hq : MulAut (HandleFree g))⁻¹ (handleA g i) = handleA g (i - j) ∧
      (rot o k j hq : MulAut (HandleFree g))⁻¹ (handleB g i) = handleB g (i - j) := by
  obtain ⟨e₁, e₂⟩ := (blockMap_mem (p := o) (q := o + k + j) (hq := hq)
    (fA := rotImage g o k j (handleA g)) (fB := rotImage g o k j (handleB g))
    (gA := rotInvImage g o k j (handleA g)) (gB := rotInvImage g o k j (handleB g)) (by omega)
    h₂).2
  simp only [rotInvImage, if_neg h₁.not_gt] at e₁ e₂
  exact ⟨e₁, e₂⟩

/-- The exchange of two blocks and its inverse fix the handles outside them. -/
theorem rot_out {o k j : ℕ} {hq : o + k + j ≤ g} {i : ℕ} (hi : i < g)
    (ho : i < o ∨ o + k + j ≤ i) :
    ((rot o k j hq : MulAut (HandleFree g)) (handleA g i) = handleA g i ∧
      (rot o k j hq : MulAut (HandleFree g)) (handleB g i) = handleB g i) ∧
    ((rot o k j hq : MulAut (HandleFree g))⁻¹ (handleA g i) = handleA g i ∧
      (rot o k j hq : MulAut (HandleFree g))⁻¹ (handleB g i) = handleB g i) :=
  blockMap_out (p := o) (q := o + k + j) hi ho

/-- The exchange moves the word of the first block with it. -/
theorem rot_seg_fst {o k j : ℕ} {hq : o + k + j ≤ g} :
    (rot o k j hq : MulAut (HandleFree g)) (seg g o (o + k)) = seg g (o + j) (o + j + k) :=
  (rot_seg hq).1.1

/-- The twist and its inverse fix a handle outside its block. -/
theorem sepTwist_out {p q : ℕ} {hq : q ≤ g} {i : ℕ} (hi : i < g) (ho : i < p ∨ q ≤ i) :
    ((sepTwist p q hq : MulAut (HandleFree g)) (handleA g i) = handleA g i ∧
      (sepTwist p q hq : MulAut (HandleFree g)) (handleB g i) = handleB g i) ∧
    ((sepTwist p q hq : MulAut (HandleFree g))⁻¹ (handleA g i) = handleA g i ∧
      (sepTwist p q hq : MulAut (HandleFree g))⁻¹ (handleB g i) = handleB g i) :=
  blockMap_out (p := p) (q := q) hi ho

/-- The twist and its inverse fix the word of its block. -/
theorem sepTwist_fix_seg {p q : ℕ} {hq : q ≤ g} :
    (sepTwist p q hq : MulAut (HandleFree g)) (seg g p q) = seg g p q ∧
      (sepTwist p q hq : MulAut (HandleFree g))⁻¹ (seg g p q) = seg g p q :=
  blockMap_seg

/-- The bounding pair map fixes the word of its block. -/
theorem bpMap_seg_block {p h : ℕ} {hh : h < g} :
    (bpMap p h hh : MulAut (HandleFree g)) (seg g p (h + 1)) = seg g p (h + 1) :=
  blockMap_seg.1

end StableMappingClass.Torelli
