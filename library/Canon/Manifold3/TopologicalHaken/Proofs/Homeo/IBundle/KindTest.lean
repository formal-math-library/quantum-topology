/-
The test of pieces that are interval bundles over closed surfaces.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.IBundle.PieceHomeo
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.Cover

/-!
# The kind of interval bundles

A certificate of an interval bundle lists a code of a closed surface group, the colours of the
sides, walks to all labels, an isomorphism of the presented group of the piece with that of the
code, and closed walks in the sides at one label whose images are the products of two
generators.  Then a boundary group has index at most two.  Conversely every piece with a boundary
group of finite index has a certificate, and two certified pieces have a signed coloured
homeomorphism exactly when the codes and the sets of colours agree.

## Main definitions

* `LowDimensionalTopology.IBundle.BundleCert`, `bundleTest`, `bundleSame`.

## Main results

* `LowDimensionalTopology.IBundle.hasFiniteIndexBoundary_of_bundleTest`, `exists_bundleTest`.
* `LowDimensionalTopology.IBundle.bundleSame_iff_signedHomeo`.
* `LowDimensionalTopology.IBundle.primrec_bundleTest`, `primrec_bundleSame`.
-/

open Set Topology Subgroup Function
open LowDimensionalTopology.ListedGroup LowDimensionalTopology.Refuter LowDimensionalTopology.Sol
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (GenWord)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open Canon (manifoldBoundary)

noncomputable section

-- The types of certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.IBundle

/-- A certificate: a code and the colours of the sides, walks to all labels with an isomorphism,
and a label with closed walks and derivations. -/
abbrev BundleCert : Type :=
  (SurfaceCode × List ℕ) × ((ℕ × List (List ℕ)) × IsoCert) ×
    (ℕ × List (List ℕ)) × List Derivation

/-- The walk listed for two generators is closed in the sides and means their product. -/
def walkCheck (x : PieceInput) (t : BundleCert) (k : ℕ) : Bool :=
  isWalk x.sides t.2.2.1.1 t.2.2.1.1 (t.2.2.1.2.getD k []) &&
    isTrivialWord (presentation t.1.1)
      (substitute t.2.1.2.1.1.1 (walkWord (t.2.2.1.2.getD k [])) ++
        [(k % (presentation t.1.1).1, false), (k / (presentation t.1.1).1, false)])
      (t.2.2.2.getD k [])

/-- **The test of an interval bundle over a closed surface.** -/
def bundleTest (x : PieceInput) (t : BundleCert) : Bool :=
  decide (t.1.2 = (sideList x.1).map x.colourOf) && !decide (t.1.1.2 = 0) &&
    treeTest x.1 t.2.1.1.1 t.2.1.1.2 &&
    isoTest (listPresentation x.1 t.2.1.1.2) (presentation t.1.1) t.2.1.2 &&
    (List.range ((presentation t.1.1).1 * (presentation t.1.1).1)).all (walkCheck x t)

/-- Two certificates agree: one code and one set of colours. -/
def bundleSame (s t : BundleCert) : Bool :=
  decide (s.1.1 = t.1.1) && s.1.2.all (fun i => decide (t.1.2.idxOf i < t.1.2.length)) &&
    t.1.2.all fun i => decide (s.1.2.idxOf i < s.1.2.length)

/-- A subgroup with the products of two generators has finite index. -/
theorem finiteIndex_of_forall_mul_mem {G : Type*} [Group G] {n : ℕ} {f : ℕ → G} (hn : 0 < n)
    (hgen : closure {x | ∃ k < n, f k = x} = ⊤) {H : Subgroup G}
    (h : ∀ i < n, ∀ j < n, f i * f j ∈ H) : H.FiniteIndex := by
  have key : ∀ u : G, u ∈ H ∨ f 0 * u ∈ H := fun u => by
    have hu : u ∈ closure {x | ∃ k < n, f k = x} := by rw [hgen]; trivial
    induction hu using closure_induction_left with
    | one => exact Or.inl H.one_mem
    | mul_left z hz u _ ih =>
      obtain ⟨i, hi, rfl⟩ := hz
      rcases ih with ih | ih
      · exact Or.inr (by rw [← mul_assoc]; exact H.mul_mem (h 0 hn i hi) ih)
      · refine Or.inl ?_
        rw [show f i * u = f i * f 0 * (f 0 * f 0)⁻¹ * (f 0 * u) by group]
        exact H.mul_mem (H.mul_mem (h i hi 0 hn) (H.inv_mem (h 0 hn 0 hn))) ih
    | inv_mul_cancel z hz u _ ih =>
      obtain ⟨i, hi, rfl⟩ := hz
      rcases ih with ih | ih
      · refine Or.inr ?_
        rw [show f 0 * ((f i)⁻¹ * u) = f 0 * f 0 * (f i * f 0)⁻¹ * u by group]
        exact H.mul_mem (H.mul_mem (h 0 hn 0 hn) (H.inv_mem (h i hi 0 hn))) ih
      · refine Or.inl ?_
        rw [show (f i)⁻¹ * u = (f 0 * f i)⁻¹ * (f 0 * u) by group]
        exact H.mul_mem (H.inv_mem (h 0 hn i hi)) ih
  let c : Bool → G ⧸ H := fun b => QuotientGroup.mk (bif b then 1 else (f 0)⁻¹)
  have hc : Surjective c := fun q => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    rcases key u with hu | hu
    · exact ⟨true, QuotientGroup.eq.2 (by simpa using hu)⟩
    · exact ⟨false, QuotientGroup.eq.2 (by simpa using hu)⟩
  have : Finite (G ⧸ H) := Finite.of_surjective c hc
  exact Subgroup.finiteIndex_of_finite_quotient

variable {x : PieceInput} {t : BundleCert}

/-- **The walk group at a label is the group of its boundary point.** -/
theorem exists_equiv_walkSubgroup (hx : IsPiece x) {a : ℕ} {P : List (List ℕ)}
    (hP : treeTest x.1 a P = true) {v : ℕ} (hv : SameMember x.sides v v) :
    ∃ Φ : FundamentalGroup x.space (hx.boundaryPoint hv : x.space) ≃*
        listedGroup (listPresentation x.1 P),
      (FundamentalGroup.map (boundaryIncl x.space) (hx.boundaryPoint hv)).range.map Φ.toMonoidHom =
        walkSubgroup x.1 P (sideList x.1) v := by
  have hL : ∀ m ∈ sideList x.1, ∃ M ∈ x.1.2, m ⊆ M := fun m hm =>
    exists_superset_of_mem_sideList hm
  have ha := (treeTest_iff.1 hP).2.1
  obtain ⟨γ, hγ⟩ := exists_path_toListed_eq_one hP hL hv ha
  have hcongr : ∀ {s t : Set x.space}, s = t → ∀ (p : x.space) (hs : p ∈ s) (ht : p ∈ t)
      (δ : Path p (labelVertex ha)),
      FundamentalGroup.peripheralSubgroupB s ⟨p, hs⟩ δ =
        FundamentalGroup.peripheralSubgroupB t ⟨p, ht⟩ δ := by
    rintro s t rfl p hs ht δ
    rfl
  have hper : FundamentalGroup.peripheralSubgroupB (manifoldBoundary 3 x.space)
      (hx.boundaryPoint hv) γ =
      FundamentalGroup.peripheralSubgroupB (sublistPart x.1 (sideList x.1))
        (partVertex hL hv) γ :=
    hcongr (Set.ext fun p => hx.mem_manifoldBoundary_iff) _ _ _ _
  refine ⟨(fundamentalGroupMulEquivOfPath γ).trans (loopEquiv hP ha), ?_⟩
  rw [← map_peripheralSubgroupB hP hL hv ha γ hγ, ← hper]
  unfold FundamentalGroup.peripheralSubgroupB
  rw [Subgroup.map_map]
  rfl

/-- The parts of a passing test. -/
theorem bundleTest_iff : bundleTest x t = true ↔ t.1.2 = (sideList x.1).map x.colourOf ∧
    t.1.1.2 ≠ 0 ∧ treeTest x.1 t.2.1.1.1 t.2.1.1.2 = true ∧
    isoTest (listPresentation x.1 t.2.1.1.2) (presentation t.1.1) t.2.1.2 = true ∧
    ∀ k < (presentation t.1.1).1 * (presentation t.1.1).1, walkCheck x t k = true := by
  simp only [bundleTest, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, List.all_eq_true, List.mem_range, and_assoc, ne_eq]

/-- The presentation of a code of positive genus has generators. -/
theorem presentation_pos {c : SurfaceCode} (h : c.2 ≠ 0) : 0 < (presentation c).1 := by
  obtain ⟨ε, g⟩ := c
  cases ε <;> simp [presentation] <;> omega

/-- A certified piece has a label on its sides. -/
theorem exists_sameMember_of_bundleTest (h : bundleTest x t = true) :
    SameMember x.sides t.2.2.1.1 t.2.2.1.1 := by
  obtain ⟨-, hg, -, -, hw⟩ := bundleTest_iff.1 h
  have := hw 0 (Nat.mul_pos (presentation_pos hg) (presentation_pos hg))
  simp only [walkCheck, Bool.and_eq_true] at this
  exact sameMember_left this.1

/-- A certified piece has sides. -/
theorem sideList_ne_nil_of_bundleTest (h : bundleTest x t = true) : sideList x.1 ≠ [] := by
  obtain ⟨-, -, m, hm, -, -⟩ := exists_sameMember_of_bundleTest h
  exact List.ne_nil_of_mem hm

/-- **A certified piece has a boundary group of finite index.** -/
theorem hasFiniteIndexBoundary_of_bundleTest (hx : IsPiece x) (h : bundleTest x t = true) :
    HasFiniteIndexBoundary x.space := by
  have hv := exists_sameMember_of_bundleTest h
  obtain ⟨-, hg, hP, hiso, hw⟩ := bundleTest_iff.1 h
  obtain ⟨e, he⟩ := exists_mulEquiv_of_isoTest hiso
  obtain ⟨Φ, hΦ⟩ := exists_equiv_walkSubgroup hx hP hv
  set n := (presentation t.1.1).1
  refine ⟨hx.boundaryPoint hv, ⟨?_⟩⟩
  rw [← Subgroup.index_map_equiv _ (Φ.trans e)]
  refine (finiteIndex_of_forall_mul_mem (presentation_pos hg) (closure_gen _)
    fun i hi j hj => ?_).index_ne_zero
  have hk : i * n + j < n * n :=
    Nat.lt_of_lt_of_le (by rw [Nat.succ_mul]; omega : i * n + j < i.succ * n)
      (Nat.mul_le_mul_right n hi)
  have hdiv : (i * n + j) / n = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (presentation_pos hg), Nat.div_eq_of_lt hj,
      zero_add]
  have hmod : (i * n + j) % n = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have := hw _ hk
  simp only [walkCheck, Bool.and_eq_true, n, hdiv, hmod] at this
  obtain ⟨hl, hd⟩ := this
  have h1 := eq_one_of_isTrivialWord hd
  rw [listedVal_append, ← he, ← toListed_wordVal, wordVal_walkWord] at h1
  rw [show ([(j, false), (i, false)] : GenWord) = [(j, false)] ++ [(i, false)] from rfl,
    listedVal_append, listedVal_neg, listedVal_neg, ← mul_inv_rev, mul_inv_eq_one] at h1
  have hmem : walkElt x.1 t.2.1.1.2 (t.2.2.1.2.getD (i * n + j) []) ∈
      walkSubgroup x.1 t.2.1.1.2 (sideList x.1) t.2.2.1.1 :=
    Subgroup.subset_closure ⟨_, hl, rfl⟩
  rw [← hΦ] at hmem
  obtain ⟨g, hg', hge⟩ := hmem
  exact ⟨g, hg', (congrArg e hge).trans h1⟩

/-- The colours of the sides are the colours of the boundary. -/
theorem range_boundaryColour (hx : IsPiece x) :
    range hx.boundaryColour = {i | i ∈ (sideList x.1).map x.colourOf} := by
  refine Subset.antisymm ?_ fun i hi => ?_
  · rintro _ ⟨p, rfl⟩
    obtain ⟨u, hu, hp⟩ := hx.exists_side p
    exact List.mem_map.2 ⟨u, hu, (hx.boundaryColour_eq hu hp).symm⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hi
    exact hx.exists_boundaryColour_eq hu

/-- **Every piece with a boundary group of finite index is certified.** -/
theorem exists_bundleTest (hx : IsPiece x) (hfin : HasFiniteIndexBoundary x.space) :
    ∃ t, bundleTest x t = true := by
  obtain ⟨a, P, hP⟩ := exists_pieceTree hx
  obtain ⟨v, hv, hcase⟩ := hx.exists_label_bundle hfin
  obtain ⟨Φ, hΦ⟩ := exists_equiv_walkSubgroup hx hP hv
  obtain ⟨c, hc, ψ, hmem⟩ : ∃ c : SurfaceCode, c.2 ≠ 0 ∧
      ∃ ψ : FundamentalGroup x.space (hx.boundaryPoint hv : x.space) ≃*
          listedGroup (presentation c),
        ∀ i < (presentation c).1, ∀ j < (presentation c).1,
          gen (presentation c) i * gen (presentation c) j ∈
            (FundamentalGroup.map (boundaryIncl x.space) (hx.boundaryPoint hv)).range.map
              ψ.toMonoidHom := by
    rcases hcase with ⟨hall, hidx, hconn⟩ | ⟨hb, -⟩
    · obtain ⟨k, hk, ⟨f⟩⟩ := hx.exists_surfaceGroup_of_forall_joined hall hidx hconn
      obtain ⟨s, hs⟩ := exists_squares_iso k
      refine ⟨(false, k), by simp; omega, f.trans s, fun i hi j hj => ?_⟩
      obtain ⟨π, hπ, hker, hπi⟩ : ∃ π : FreeGroup (Fin k) →* listedGroup (presentation (false, k)),
          Surjective π ∧ π.ker = normalClosure {Port.SurfaceWord.squaresWord k} ∧
          ∀ i : Fin k, π (.of i) = gen (presentation (false, k)) i := by
        refine ⟨s.toMonoidHom.comp (PresentedGroup.mk _),
          s.surjective.comp (PresentedGroup.mk_surjective _), ?_, hs⟩
        exact (Subgroup.ext fun u => by simp : _ = (PresentedGroup.mk _).ker).trans
          (QuotientGroup.ker_mk' _)
      have hn := hx.forall_notMem_map (f.trans s) hidx hπ hker
      refine (Subgroup.mul_mem_iff_of_index_two
        ((Subgroup.index_map_equiv _ (f.trans s)).trans hidx)).2 ?_
      rw [show gen (presentation (false, k)) i = π (.of ⟨i, hi⟩) from (hπi ⟨i, hi⟩).symm,
        show gen (presentation (false, k)) j = π (.of ⟨j, hj⟩) from (hπi ⟨j, hj⟩).symm]
      exact iff_of_false (hn _) (hn _)
    · obtain ⟨g, hg, ⟨f⟩⟩ := hx.exists_surfaceGroup_of_bijective hb
      obtain ⟨s⟩ := nonempty_orientable_iso g
      refine ⟨(true, g), hg, f.trans s, fun i _ j _ => ?_⟩
      rw [MonoidHom.range_eq_top.2 hb.2, Subgroup.map_top_of_surjective _ (f.trans s).surjective]
      exact Subgroup.mem_top _
  obtain ⟨C, hC, hsub⟩ := exists_isoTest (Φ.symm.trans ψ)
  set n := (presentation c).1
  have hwalk : ∀ k < n * n, ∃ q : List ℕ × Derivation, isWalk x.sides v v q.1 = true ∧
      isTrivialWord (presentation c) (substitute C.1.1.1 (walkWord q.1) ++
        [(k % n, false), (k / n, false)]) q.2 = true := fun k hk => by
    have hn : 0 < n := presentation_pos hc
    obtain ⟨g, hg, hge⟩ := hmem (k / n) (Nat.div_lt_iff_lt_mul hn |>.2 hk) (k % n)
      (Nat.mod_lt _ hn)
    have hw : Φ g ∈ walkSubgroup x.1 P (sideList x.1) v := hΦ ▸ Subgroup.mem_map_of_mem _ hg
    obtain ⟨l, hl, hle⟩ := (mem_walkSubgroup (fun m hm => exists_superset_of_mem_sideList hm)
      hv).1 hw
    have h1 : listedVal (presentation c) (substitute C.1.1.1 (walkWord l) ++
        [(k % n, false), (k / n, false)]) = 1 := by
      rw [listedVal_append, ← hsub, ← toListed_wordVal, wordVal_walkWord,
        show toListed x.1 P (NormalSurfaces.Conjugacy.walkVal (stepVal x.1) l) = Φ g from hle,
        show ([(k % n, false), (k / n, false)] : GenWord) = [(k % n, false)] ++ [(k / n, false)]
          from rfl, listedVal_append, listedVal_neg, listedVal_neg, ← mul_inv_rev, mul_inv_eq_one]
      simpa [gen] using hge
    obtain ⟨d, hd⟩ := exists_isTrivialWord h1
    exact ⟨(l, d), hl, hd⟩
  choose q hq using fun k : Fin (n * n) => hwalk k k.2
  refine ⟨((c, (sideList x.1).map x.colourOf), ((a, P), C),
    (v, List.ofFn fun k => (q k).1), List.ofFn fun k => (q k).2),
    bundleTest_iff.2 ⟨rfl, hc, hP, hC, fun k hk => ?_⟩⟩
  have hk' : k < n * n := hk
  simp only [walkCheck, Bool.and_eq_true]
  rw [List.getD_eq_getElem _ _ (by simpa using hk'), List.getD_eq_getElem _ _ (by simpa using hk'),
    List.getElem_ofFn, List.getElem_ofFn]
  exact hq ⟨k, hk'⟩

/-- **Certified pieces have a signed coloured homeomorphism exactly when the certificates
agree.** -/
theorem bundleSame_iff_signedHomeo {y : PieceInput} {s : BundleCert} (e : Bool) (hx : IsPiece x)
    (hy : IsPiece y) (ht : bundleTest x t = true) (hs : bundleTest y s = true) :
    bundleSame t s = true ↔ SignedHomeo x y e := by
  obtain ⟨hcx, hgx, hP, hix, -⟩ := bundleTest_iff.1 ht
  obtain ⟨hcy, hgy, hQ, hiy, -⟩ := bundleTest_iff.1 hs
  obtain ⟨ex, -⟩ := exists_mulEquiv_of_isoTest hix
  obtain ⟨ey, -⟩ := exists_mulEquiv_of_isoTest hiy
  let lx := loopEquiv hP (treeTest_iff.1 hP).2.1
  let ly := loopEquiv hQ (treeTest_iff.1 hQ).2.1
  rw [hx.signedHomeo_iff_of_hasFiniteIndexBoundary hy
      (hasFiniteIndexBoundary_of_bundleTest hx ht) (hasFiniteIndexBoundary_of_bundleTest hy hs)
      (labelVertex (treeTest_iff.1 hP).2.1) (labelVertex (treeTest_iff.1 hQ).2.1) e,
    range_boundaryColour hx, range_boundaryColour hy, ← hcx, ← hcy, bundleSame]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.idxOf_lt_length_iff]
  constructor
  · rintro ⟨⟨hcode, h1⟩, h2⟩
    exact ⟨⟨(lx.trans (ex.trans (hcode ▸ ey.symm))).trans ly.symm⟩,
      Set.ext fun i => ⟨h1 i, h2 i⟩⟩
  · rintro ⟨⟨φ⟩, hcol⟩
    exact ⟨⟨eq_of_mulEquiv hgx hgy ((ex.symm.trans ((lx.symm.trans φ).trans ly)).trans ey),
      fun i hi => (Set.ext_iff.1 hcol i).1 hi⟩, fun i hi => (Set.ext_iff.1 hcol i).2 hi⟩

section Computability

open Primrec

/-- **The test is primitive recursive.** -/
theorem primrec_bundleTest : Primrec₂ bundleTest := by
  have hx : Primrec fun z : PieceInput × BundleCert => z.1.1 := fst.comp fst
  have hcol : Primrec fun z : PieceInput × BundleCert => (sideList z.1.1).map z.1.colourOf :=
    list_map (primrec_sideList.comp hx)
      ((list_getD 0).comp (snd.comp (snd.comp (fst.comp fst)))
        ((list_getD 0).comp snd (Primrec.const 0))).to₂
  have hc : Primrec fun z : PieceInput × BundleCert => presentation z.2.1.1 :=
    primrec_presentation.comp (fst.comp (fst.comp snd))
  have hiso : Primrec fun z : PieceInput × BundleCert => z.2.2.1 := fst.comp (snd.comp snd)
  have hP : Primrec fun z : PieceInput × BundleCert => listPresentation z.1.1 z.2.2.1.1.2 :=
    primrec_listPresentation.comp hx (snd.comp (fst.comp hiso))
  have hcheck : Primrec₂ fun (z : PieceInput × BundleCert) k => walkCheck z.1 z.2 k := by
    have hd : Primrec fun w : (PieceInput × BundleCert) × ℕ => w.1.1.sides :=
      (fst.comp (hx.comp fst)).pair (primrec_sideList.comp (hx.comp fst))
    have hv : Primrec fun w : (PieceInput × BundleCert) × ℕ => w.1.2.2.2.1.1 :=
      fst.comp (fst.comp (snd.comp (snd.comp (snd.comp fst))))
    have hl : Primrec fun w : (PieceInput × BundleCert) × ℕ => w.1.2.2.2.1.2.getD w.2 [] :=
      (list_getD []).comp (snd.comp (fst.comp (snd.comp (snd.comp (snd.comp fst))))) snd
    have hn : Primrec fun w : (PieceInput × BundleCert) × ℕ => (presentation w.1.2.1.1).1 :=
      fst.comp (hc.comp fst)
    have hf : Primrec fun w : (PieceInput × BundleCert) × ℕ => w.1.2.2.1.2.1.1.1 :=
      fst.comp (fst.comp (fst.comp (snd.comp (hiso.comp fst))))
    have hword : Primrec fun w : (PieceInput × BundleCert) × ℕ =>
        substitute w.1.2.2.1.2.1.1.1 (walkWord (w.1.2.2.2.1.2.getD w.2 [])) ++
          [(w.2 % (presentation w.1.2.1.1).1, false),
            (w.2 / (presentation w.1.2.1.1).1, false)] :=
      list_append.comp (primrec_substitute.comp hf (primrec_walkWord.comp hl))
        (list_cons.comp ((Primrec.nat_mod.comp snd hn).pair (Primrec.const false))
          (list_cons.comp ((Primrec.nat_div.comp snd hn).pair (Primrec.const false))
            (Primrec.const [])))
    have hder : Primrec fun w : (PieceInput × BundleCert) × ℕ => w.1.2.2.2.2.getD w.2 [] :=
      (list_getD []).comp (snd.comp (snd.comp (snd.comp (snd.comp fst)))) snd
    exact (Primrec.and.comp (primrec_isWalk.comp (hd.pair ((hv.pair hv).pair hl)))
      (primrec_isTrivialWord.comp ((hc.comp fst).pair (hword.pair hder)))).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (Primrec.eq.comp (snd.comp (fst.comp snd)) hcol).decide
      (Primrec.not.comp (Primrec.eq.comp (snd.comp (fst.comp (fst.comp snd)))
        (Primrec.const 0)).decide))
      ((primrec_treeTest.comp (hx.pair (fst.comp hiso))).of_eq fun _ => rfl))
      ((primrec_isoTest.comp ((hP.pair hc).pair (snd.comp hiso))).of_eq fun _ => rfl))
    (NormalSurfaces.Conjugacy.primrec_all_range
      (Primrec.nat_mul.comp (fst.comp hc) (fst.comp hc)) hcheck)).to₂

/-- Agreement is primitive recursive. -/
theorem primrec_bundleSame : Primrec₂ bundleSame := by
  have h : ∀ f g : BundleCert × BundleCert → List ℕ, Primrec f → Primrec g →
      Primrec fun z => (f z).all fun i => decide ((g z).idxOf i < (g z).length) := fun f g hf hg =>
    NormalSurfaces.Conjugacy.primrec_all_list hf
      (Primrec.nat_lt.comp (list_idxOf.comp snd (hg.comp fst))
        (list_length.comp (hg.comp fst))).decide.to₂
  exact (Primrec.and.comp (Primrec.and.comp
    (Primrec.eq.comp (fst.comp (fst.comp fst)) (fst.comp (fst.comp snd))).decide
    (h _ _ (snd.comp (fst.comp fst)) (snd.comp (fst.comp snd))))
    (h _ _ (snd.comp (fst.comp snd)) (snd.comp (fst.comp fst)))).to₂

end Computability

end LowDimensionalTopology.IBundle

end
