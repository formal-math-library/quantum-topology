/-
The test of the isomorphisms of two lattice vertices given by words.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphCode.Witness.Vertex
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.MemberTest
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.PairExistence
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.LatticeMirrors
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.LatticeTranslations

/-!
# The test of two lattice vertices

Two marked lattice vertices are given by presentations, parities and words.  A certificate of
exact lattices of two sizes on each side, reasons for the pairs of short tuples and the checks of
the isomorphisms give the list of their members, each with its word map.  Two certified marked
vertices have such a certificate.

## Main definitions

* `LowDimensionalTopology.Exact.LatticePairCert`, `LowDimensionalTopology.Exact.pairWordMaps`,
  `LowDimensionalTopology.Exact.latticePairTest`.

## Main results

* `LowDimensionalTopology.Exact.isMemberList_of_latticePairTest`: soundness.
* `LowDimensionalTopology.Exact.exists_latticePairTest`: completeness.
* `LowDimensionalTopology.Exact.primrec_latticePairTest`, `LowDimensionalTopology.Exact.primrec_pairWordMaps`.
-/

open Hyperbolic Hyperbolic.HalfSpaceModel NormalSurfaces.Conjugacy
open LowDimensionalTopology.GraphSystems LowDimensionalTopology.AffineGluing

noncomputable section

namespace LowDimensionalTopology.Exact

/-- The exact matrices, two lattice codes and their certificate. -/
abbrev PairSide : Type := (List Mat × LatticeCode × LatticeCode) × List Choice × RootCert

/-- The two sides, the bounds of the sizes, the reasons and the checks of the members. -/
abbrev LatticePairCert : Type :=
  (PairSide × PairSide) × (SizeBounds × List PairReason) × List MemberCheck

/-- The first generators of the cusps of both codes are even. -/
def sideParity (s : List Bool) (A : PairSide) : Bool :=
  (A.1.2.1.cusps ++ A.1.2.2.cusps).all fun c => !wordParity s c.fstGen

/-- The lattices of the first vertex with the demands of the sizes and of its gaps. -/
def sourceTest (P Q : Presentation) (C : LatticePairCert) : Bool :=
  latticeTest P (C.1.1.1.1, [C.1.1.1.2.1, C.1.1.1.2.2])
    ([[(sourceSize P C.1.1.1.1 C.1.1.1.2.1 C.1.1.1.2.2 C.2.1.1, [])]] ++
      [[(([], sourceGaps P Q C.1.1.1.1 C.1.2.1.2.2.nearList C.1.1.1.2.2.nearList C.2.1.2), [])]] ++
      sourceDemands P C.1.1.1.1 C.1.1.1.2.1 C.2.1.1 ++ []) C.1.1.2

/-- The lattices of the second vertex with the demands of the sizes and of its gaps. -/
def targetTest (P Q : Presentation) (C : LatticePairCert) : Bool :=
  latticeTest Q (C.1.2.1.1, [C.1.2.1.2.1, C.1.2.1.2.2])
    ([[(targetSize Q C.1.2.1.1 C.1.2.1.2.1 C.1.2.1.2.2 C.2.1.1, [])]] ++
      [[(([], targetGaps P Q C.1.2.1.1 C.1.2.1.2.2.nearList C.1.1.1.2.2.nearList C.2.1.2), [])]] ++
      []) C.1.2.2

/-- The word maps of the isomorphisms. -/
def pairWordMaps (P Q : Presentation) (C : LatticePairCert) : List (List GenWord) :=
  (members P Q C.1.2.1.2.2.nearList C.1.1.1.2.2.nearList C.2.1.2).map Prod.fst

/-- **The test of two lattice vertices.** -/
def latticePairTest (P Q : Presentation) (s s' : List Bool) (ws ws' : List EndWords)
    (us us' : List GenWord) (C : LatticePairCert) : Bool :=
  sideParity s C.1.1 && sideParity s' C.1.2 &&
    pairTest P Q s s' C.1.2.1.2.2.nearList C.1.1.1.2.2.nearList C.2.1.2 &&
    sourceTest P Q C && targetTest P Q C && membersTest Q ws ws' us us' (pairWordMaps P Q C) C.2.2

variable {P Q : Presentation} {s s' : List Bool} {K : Subgroup (listedGroup P)}
  {K' : Subgroup (listedGroup Q)}

/-- A clause of obligations alone says that they hold. -/
theorem holds_of_meets {θ : ℝ} {O : Obligations} (h : Meets θ P [[(O, [])]]) : Holds θ O := by
  obtain ⟨a, ha, hO, -⟩ := h _ List.mem_cons_self
  rw [List.mem_singleton] at ha
  subst ha
  exact hO

/-- The first generators of passing codes are in the even subgroup. -/
theorem fstGen_mem_of_sideParity (hK : ∀ w, listedVal P w ∈ K ↔ wordParity s w = false)
    {A : PairSide} (h : sideParity s A = true) :
    ∀ L ∈ [A.1.2.1, A.1.2.2], ∀ c ∈ L.cusps, listedVal P c.fstGen ∈ K := fun L hL c hc => by
  rw [sideParity, List.all_eq_true] at h
  have hmem : c ∈ A.1.2.1.cusps ++ A.1.2.2.cusps := by
    rcases List.mem_cons.1 hL with rfl | hL
    · exact List.mem_append_left _ hc
    · rw [List.mem_singleton] at hL
      exact List.mem_append_right _ (hL ▸ hc)
  exact (hK _).2 (by simpa using h c hmem)

/-- **Passing lattices and reasons list all isomorphisms that keep the even subgroups**, up to
inner automorphisms. -/
theorem exists_isos_of_latticePairTest [K.Normal] [K.FiniteIndex] [K'.Normal] [K'.FiniteIndex]
    (hs : s.length ≤ P.1) (hK : ∀ w, listedVal P w ∈ K ↔ wordParity s w = false)
    (hK' : ∀ w, listedVal Q w ∈ K' ↔ wordParity s' w = false)
    (htf : ∀ g ∈ K, IsOfFinOrder g → g = 1) (htf' : ∀ g ∈ K', IsOfFinOrder g → g = 1)
    {C : LatticePairCert} (hside : sideParity s C.1.1 = true) (hside' : sideParity s' C.1.2 = true)
    (hpair : pairTest P Q s s' C.1.2.1.2.2.nearList C.1.1.1.2.2.nearList C.2.1.2 = true)
    (hsrc : sourceTest P Q C = true) (htgt : targetTest P Q C = true) :
    ∃ e : Fin (pairWordMaps P Q C).length → listedGroup P ≃* listedGroup Q,
      (∀ k, K.map (e k).toMonoidHom = K') ∧
      (∀ k w, e k (listedVal P w) = listedVal Q (substitute (pairWordMaps P Q C)[k] w)) ∧
      ∀ φ : listedGroup P ≃* listedGroup Q, K.map φ.toMonoidHom = K' →
        ∃ k x, ∀ g, φ g = x * e k g * x⁻¹ := by
  obtain ⟨θ, ρ, hρ, hm, hcert⟩ := exists_of_latticeTest hsrc
  obtain ⟨θ', ρ', hρ', hm', hcert'⟩ := exists_of_latticeTest htgt
  simp only [meets_append, meets_nil, and_true] at hm hm'
  obtain ⟨⟨hsize, hgap⟩, hdem⟩ := hm
  obtain ⟨hsize', hgap'⟩ := hm'
  have hmem := fstGen_mem_of_sideParity hK hside
  have hmem' := fstGen_mem_of_sideParity hK' hside'
  have hD := hcert _ List.mem_cons_self K (hmem _ List.mem_cons_self)
  have hL := hcert _ (List.mem_cons_of_mem _ List.mem_cons_self) K
    (hmem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hD' := hcert' _ List.mem_cons_self K' (hmem' _ List.mem_cons_self)
  have hL' := hcert' _ (List.mem_cons_of_mem _ List.mem_cons_self) K'
    (hmem' _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨hsmall, hS, hS'⟩ := isSmallFor_of_sizes hρ hρ' (zero_lt_one.trans hD.one_lt_bigRadius)
    (zero_lt_one.trans hL.one_lt_bigRadius) (zero_lt_one.trans hL'.one_lt_bigRadius)
    (holds_of_meets hsize) hdem (holds_of_meets hsize')
  obtain ⟨e, heK, he, hlist⟩ := exists_isos_of_pairTest hs hK hK' hρ hρ' hpair
    (holds_of_meets hgap).2 (holds_of_meets hgap').2
  have hlen : (pairWordMaps P Q C).length =
      (members P Q C.1.2.1.2.2.nearList C.1.1.1.2.2.nearList C.2.1.2).length := List.length_map _
  refine ⟨fun k => e (k.cast hlen), fun k => heK _, fun k w => ?_, fun φ hφ => ?_⟩
  · rw [he (k.cast hlen) w]
    exact congrArg (fun t => listedVal Q (substitute t w))
      (List.getElem_map (h := k.2) Prod.fst).symm
  · obtain ⟨k, x, hx⟩ := hD.isCertificate.exists_conj_eq htf htf' hD'.isCertificate hsmall
      hL.isCertificate hL'.isCertificate rfl rfl (genSet P) (genSet Q) hS hS' closure_genSet e
      hlist φ hφ
    exact ⟨k.cast hlen.symm, x, hx⟩

variable {X : MarkedVertex (listedGroup P)} {X' : MarkedVertex (listedGroup Q)}
  {ws ws' : List EndWords} {us us' : List GenWord} {o o' mo mo' : ℕ} {J J' : Type*}
  {D₀ : LatticeData (listedGroup P) J} {D₀' : LatticeData (listedGroup Q) J'}
  {ρ₀ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
  {ρ₀' : listedGroup Q →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}

/-- Lying at the place of a word map is lying at the place of its isomorphism. -/
theorem wordLies_iff_latticeLies {ts : List (List GenWord)}
    {e : Fin ts.length → listedGroup P ≃* listedGroup Q}
    (he : ∀ k w, e k (listedVal P w) = listedVal Q (substitute ts[k] w)) {i : ℕ}
    (hi : i < ts.length) (ψ : listedGroup P ≃* listedGroup Q) :
    wordLies ((ts.map some).getD i none) ψ ↔ LatticeData.latticeLies e i ψ := by
  have hopt : (ts.map some).getD i none = some ts[i] := by simp [hi]
  have hgen : ∀ k, e ⟨i, hi⟩ (listedVal P [(k, true)]) = listedVal Q (ts[i].getD k []) :=
    fun k => by rw [he, listedVal_substitute_single]; rfl
  simp only [wordLies, hopt, Option.mem_def, Option.some.injEq, forall_eq']
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨hi, listedVal Q g, DFunLike.congr_fun (MonoidHom.eq_of_eqOn_dense
      (closure_genSet (P := P)) (f := ψ.toMonoidHom)
      (g := (MulAut.conj (listedVal Q g)).toMonoidHom.comp (e ⟨i, hi⟩).toMonoidHom)
      fun x hx => ?_)⟩
    obtain ⟨w, hw, rfl⟩ := mem_valueSet.1 hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hw
    simpa [hgen] using hg k (List.mem_range.1 hk)
  · rintro ⟨_, x, hx⟩
    obtain ⟨g, rfl⟩ := exists_listedVal_eq x
    exact ⟨g, fun k _ => by rw [hx, hgen]⟩

/-- A list of members serves for a predicate that agrees at its places. -/
theorem isMemberList_congr {L : List Member} {lies lies' : ℕ →
    listedGroup P ≃* listedGroup Q → Prop}
    (h : IsMemberList X X' L lies) (hl : ∀ i < L.length, ∀ ψ, lies' i ψ ↔ lies i ψ) :
    IsMemberList X X' L lies' where
  bounded := h.bounded
  nodup := h.nodup
  mem_ends := h.mem_ends
  exists_member ψ σ M hψ hσ := by
    obtain ⟨i, k, hk, hlie, hin⟩ := h.exists_member ψ σ M hψ hσ
    exact ⟨i, k, hk, (hl i (List.getElem?_eq_some_iff.1 hk).1 ψ).2 hlie, hin⟩
  realised i k hk x σ M hx := by
    obtain ⟨ψ, hψ, hlie, hin⟩ := h.realised i k hk x σ M hx
    exact ⟨ψ, hψ, (hl i (List.getElem?_eq_some_iff.1 hk).1 ψ).2 hlie, hin⟩
  agree_end := h.agree_end
  mirror_fun := h.mirror_fun
  inner_or_small i k hk := (h.inner_or_small i k hk).imp_left fun hi ψ ψ' σ σ' M M' h1 h2 =>
    hi ψ ψ' σ σ' M M' ((hl i (List.getElem?_eq_some_iff.1 hk).1 ψ).1 h1)
      ((hl i (List.getElem?_eq_some_iff.1 hk).1 ψ').1 h2)

/-- **A passing test gives the members** of two marked lattice vertices, with their word maps. -/
theorem isMemberList_of_latticePairTest [X.parity.ker.FiniteIndex] [X'.parity.ker.FiniteIndex]
    (hX : IsCodedVertex P X ws us o mo) (hX' : IsCodedVertex Q X' ws' us' o' mo')
    (hs : s.length ≤ P.1) (hχ : ∀ w, X.parity (listedVal P w) = 1 ↔ wordParity s w = false)
    (hχ' : ∀ w, X'.parity (listedVal Q w) = 1 ↔ wordParity s' w = false)
    (htf : ∀ g ∈ X.parity.ker, IsOfFinOrder g → g = 1)
    (htf' : ∀ g ∈ X'.parity.ker, IsOfFinOrder g → g = 1)
    (h₀' : D₀'.IsCertificate ρ₀' X'.parity.ker) (hm' : D₀'.Marks X'.ends X'.mark)
    {C : LatticePairCert} (h : latticePairTest P Q s s' ws ws' us us' C = true) :
    IsMemberList X X' (memberList o o' mo mo' C.2.2)
      fun i => wordLies (((pairWordMaps P Q C).map some).getD i none) := by
  simp only [latticePairTest, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hside, hside'⟩, hpair⟩, hsrc⟩, htgt⟩, hmem⟩ := h
  obtain ⟨e, heK, he, hcomplete⟩ := exists_isos_of_latticePairTest hs (K := X.parity.ker)
    (K' := X'.parity.ker) hχ hχ' htf htf' hside hside' hpair hsrc htgt
  refine isMemberList_congr (exists_isMemberList hX hX' h₀' hm' he heK hcomplete hmem)
    fun i hi ψ => wordLies_iff_latticeLies he ?_ ψ
  simp only [membersTest, Bool.and_eq_true, decide_eq_true_eq] at hmem
  simpa [memberList, hmem.1] using hi

/-- **Two marked lattice vertices have a passing certificate**, when the mirrors of the first are
odd involutions and the second lists every one. -/
theorem exists_latticePairTest [Finite J] [Finite J'] [X.parity.ker.FiniteIndex]
    [X'.parity.ker.FiniteIndex]
    (hX : IsCodedVertex P X ws us o mo) (hX' : IsCodedVertex Q X' ws' us' o' mo')
    (hs : s.length ≤ P.1) (hχ : ∀ w, X.parity (listedVal P w) = 1 ↔ wordParity s w = false)
    (hχ' : ∀ w, X'.parity (listedVal Q w) = 1 ↔ wordParity s' w = false)
    (htf : ∀ g ∈ X.parity.ker, IsOfFinOrder g → g = 1)
    (htf' : ∀ g ∈ X'.parity.ker, IsOfFinOrder g → g = 1)
    (h₀ : D₀.IsCertificate ρ₀ X.parity.ker) (h₀' : D₀'.IsCertificate ρ₀' X'.parity.ker)
    (hm : D₀.Marks X.ends X.mark) (hm' : D₀'.Marks X'.ends X'.mark)
    (heven : ∀ e ∈ X.ends, match X.mark e with
      | .inl f => ∀ y, X.parity (f y) = 1
      | .inr f => (∀ t, X.parity (f (t, 1)) = 1) ∧
          ∀ j, X.parity (f (1, DihedralGroup.sr j)) = Multiplicative.ofAdd 1)
    (heven' : ∀ e ∈ X'.ends, match X'.mark e with
      | .inl f => ∀ y, X'.parity (f y) = 1
      | .inr f => (∀ t, X'.parity (f (t, 1)) = 1) ∧
          ∀ j, X'.parity (f (1, DihedralGroup.sr j)) = Multiplicative.ofAdd 1)
    (hinv : ∀ j ∈ X.mirrors, X.mirror j * X.mirror j = 1 ∧ X.parity (X.mirror j) ≠ 1)
    (hall : ∀ g, g * g = 1 → X'.parity g ≠ 1 → ∃ j ∈ X'.mirrors, IsConj g (X'.mirror j)) :
    ∃ C, latticePairTest P Q s s' ws ws' us us' C = true := by
  obtain ⟨Ms, Ms', D, L, D', L', b, rs, cert, cert', -, -, hpar, hpar', hpair, hsrc, htgt⟩ :=
    exists_passing_pair h₀.injective h₀'.injective (K := X.parity.ker) (K' := X'.parity.ker) hχ hχ'
      (h₀.isTorsionFreeLattice htf) (h₀'.isTorsionFreeLattice htf')
      (h₀.exists_translation htf hm fun e he => by
        have := heven e he; revert this; rcases X.mark e with f | f <;> exact id)
      (h₀'.exists_translation htf' hm' fun e he => by
        have := heven' e he; revert this; rcases X'.mark e with f | f <;> exact id)
      (extra := []) (extra' := []) (fun _ => meets_nil) fun _ => meets_nil
  set C₀ : LatticePairCert := ((((Ms, D, L), cert), ((Ms', D', L'), cert')), (b, rs), []) with hC₀
  have hside : sideParity s C₀.1.1 = true := by
    rw [sideParity, List.all_eq_true]
    exact fun c hc => by rw [hpar c hc]; rfl
  have hside' : sideParity s' C₀.1.2 = true := by
    rw [sideParity, List.all_eq_true]
    exact fun c hc => by rw [hpar' c hc]; rfl
  obtain ⟨e, heK, he, -⟩ := exists_isos_of_latticePairTest hs (K := X.parity.ker)
    (K' := X'.parity.ker) hχ hχ' htf htf' hside hside' hpair hsrc htgt
  obtain ⟨ks, hks⟩ := exists_membersTest hX hX' h₀ h₀' htf htf' hm hm' he heK
    fun ψ hψ j hj => LatticeData.exists_isConj_mirror hall hψ (hinv j hj).1 (hinv j hj).2
  refine ⟨((((Ms, D, L), cert), ((Ms', D', L'), cert')), (b, rs), ks), ?_⟩
  simp only [latticePairTest, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨hside, hside'⟩, hpair⟩, hsrc⟩, htgt⟩, hks⟩

section Computability

open Primrec

-- The types of the intermediate tuples are long products.
set_option synthInstance.maxSize 4096

/-- The word maps are primitive recursive. -/
theorem primrec_pairWordMaps :
    Primrec fun q : (Presentation × Presentation) × LatticePairCert =>
      pairWordMaps q.1.1 q.1.2 q.2 := by
  let α := (Presentation × Presentation) × LatticePairCert
  have hL : Primrec fun q : α => q.2.1.1.1.2.2 :=
    snd.comp (snd.comp (fst.comp (fst.comp (fst.comp snd))))
  have hL' : Primrec fun q : α => q.2.1.2.1.2.2 :=
    snd.comp (snd.comp (fst.comp (snd.comp (fst.comp snd))))
  exact list_map (primrec_members.comp (Primrec.pair (Primrec.pair fst (Primrec.pair
    (primrec_nearList.comp hL') (primrec_nearList.comp hL)))
    (snd.comp (fst.comp (snd.comp snd))))) (fst.comp snd).to₂

/-- The parities at the cusps are primitive recursive. -/
theorem primrec_sideParity : Primrec₂ sideParity := by
  let α := List Bool × PairSide
  have hcs : Primrec fun q : α => q.2.1.2.1.cusps ++ q.2.1.2.2.cusps :=
    list_append.comp (primrec_cusps.comp (fst.comp (snd.comp (fst.comp snd))))
      (primrec_cusps.comp (snd.comp (snd.comp (fst.comp snd))))
  exact (primrec_all_list hcs (Primrec.not.comp (primrec_wordParity.comp (fst.comp fst)
    (primrec_fstGen.comp snd))).to₂).to₂

/-- The test of the first vertex is primitive recursive. -/
theorem primrec_sourceTest :
    Primrec fun q : (Presentation × Presentation) × LatticePairCert =>
      sourceTest q.1.1 q.1.2 q.2 := by
  let α := (Presentation × Presentation) × LatticePairCert
  have hA : Primrec fun q : α => q.2.1.1 := fst.comp (fst.comp snd)
  have hMs : Primrec fun q : α => q.2.1.1.1.1 := fst.comp (fst.comp hA)
  have hD : Primrec fun q : α => q.2.1.1.1.2.1 := fst.comp (snd.comp (fst.comp hA))
  have hL : Primrec fun q : α => q.2.1.1.1.2.2 := snd.comp (snd.comp (fst.comp hA))
  have hL' : Primrec fun q : α => q.2.1.2.1.2.2 :=
    snd.comp (snd.comp (fst.comp (snd.comp (fst.comp snd))))
  have hb : Primrec fun q : α => q.2.2.1.1 := fst.comp (fst.comp (snd.comp snd))
  have hrs : Primrec fun q : α => q.2.2.1.2 := snd.comp (fst.comp (snd.comp snd))
  have hsize := primrec_sourceSize.comp (Primrec.pair (Primrec.pair (fst.comp fst) hMs)
    (Primrec.pair (Primrec.pair hD hL) hb))
  have hgaps := primrec_sourceGaps.comp (Primrec.pair (Primrec.pair fst hMs) (Primrec.pair
    (Primrec.pair (primrec_nearList.comp hL') (primrec_nearList.comp hL)) hrs))
  have hdem := primrec_sourceDemands.comp (Primrec.pair (Primrec.pair (fst.comp fst) hMs)
    (Primrec.pair hD hb))
  exact (primrec_latticeTest.comp (Primrec.pair (Primrec.pair
    (Primrec.pair (fst.comp fst) (Primrec.pair hMs
      (list_cons.comp hD (list_cons.comp hL (Primrec.const [])))))
    (list_append.comp (list_append.comp
      (list_cons.comp (list_cons.comp (Primrec.pair hsize (Primrec.const [])) (Primrec.const []))
        (list_cons.comp (list_cons.comp (Primrec.pair (Primrec.pair (Primrec.const []) hgaps)
          (Primrec.const [])) (Primrec.const [])) (Primrec.const [])))
      hdem) (Primrec.const []))) (snd.comp hA))).of_eq fun _ => rfl

/-- The test of the second vertex is primitive recursive. -/
theorem primrec_targetTest :
    Primrec fun q : (Presentation × Presentation) × LatticePairCert =>
      targetTest q.1.1 q.1.2 q.2 := by
  let α := (Presentation × Presentation) × LatticePairCert
  have hB : Primrec fun q : α => q.2.1.2 := snd.comp (fst.comp snd)
  have hMs : Primrec fun q : α => q.2.1.2.1.1 := fst.comp (fst.comp hB)
  have hD : Primrec fun q : α => q.2.1.2.1.2.1 := fst.comp (snd.comp (fst.comp hB))
  have hL' : Primrec fun q : α => q.2.1.2.1.2.2 := snd.comp (snd.comp (fst.comp hB))
  have hL : Primrec fun q : α => q.2.1.1.1.2.2 :=
    snd.comp (snd.comp (fst.comp (fst.comp (fst.comp snd))))
  have hb : Primrec fun q : α => q.2.2.1.1 := fst.comp (fst.comp (snd.comp snd))
  have hrs : Primrec fun q : α => q.2.2.1.2 := snd.comp (fst.comp (snd.comp snd))
  have hsize := primrec_targetSize.comp (Primrec.pair (Primrec.pair (snd.comp fst) hMs)
    (Primrec.pair (Primrec.pair hD hL') hb))
  have hgaps := primrec_targetGaps.comp (Primrec.pair (Primrec.pair fst hMs) (Primrec.pair
    (Primrec.pair (primrec_nearList.comp hL') (primrec_nearList.comp hL)) hrs))
  exact (primrec_latticeTest.comp (Primrec.pair (Primrec.pair
    (Primrec.pair (snd.comp fst) (Primrec.pair hMs
      (list_cons.comp hD (list_cons.comp hL' (Primrec.const [])))))
    (list_append.comp
      (list_cons.comp (list_cons.comp (Primrec.pair hsize (Primrec.const [])) (Primrec.const []))
        (list_cons.comp (list_cons.comp (Primrec.pair (Primrec.pair (Primrec.const []) hgaps)
          (Primrec.const [])) (Primrec.const [])) (Primrec.const [])))
      (Primrec.const []))) (snd.comp hB))).of_eq fun _ => rfl

/-- The data of two vertices given by words. -/
abbrev PairData : Type :=
  ((Presentation × Presentation) × List Bool × List Bool) ×
    (List EndWords × List EndWords) × List GenWord × List GenWord

/-- **The test of two lattice vertices is primitive recursive.** -/
theorem primrec_latticePairTest :
    Primrec fun q : PairData × LatticePairCert =>
      latticePairTest q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2.1.1 q.1.2.1.2 q.1.2.2.1
        q.1.2.2.2 q.2 := by
  let α := PairData × LatticePairCert
  have hPQ : Primrec fun q : α => q.1.1.1 := fst.comp (fst.comp fst)
  have hss : Primrec fun q : α => q.1.1.2 := snd.comp (fst.comp fst)
  have hC : Primrec fun q : α => q.2 := snd
  have hz : Primrec fun q : α => (q.1.1.1, q.2) := hPQ.pair hC
  have hL : Primrec fun q : α => q.2.1.1.1.2.2 :=
    snd.comp (snd.comp (fst.comp (fst.comp (fst.comp hC))))
  have hL' : Primrec fun q : α => q.2.1.2.1.2.2 :=
    snd.comp (snd.comp (fst.comp (snd.comp (fst.comp hC))))
  have hpar := Primrec.and.comp (primrec_sideParity.comp (fst.comp hss) (fst.comp (fst.comp hC)))
    (primrec_sideParity.comp (snd.comp hss) (snd.comp (fst.comp hC)))
  have hpair := primrec_pairTest.comp (Primrec.pair (fst.comp fst) (Primrec.pair
    (Primrec.pair (primrec_nearList.comp hL') (primrec_nearList.comp hL))
    (snd.comp (fst.comp (snd.comp hC)))))
  have hmem := primrec_membersTest.comp (Primrec.pair (Primrec.pair
    (Primrec.pair (snd.comp hPQ) (snd.comp fst)) (primrec_pairWordMaps.comp hz))
    (snd.comp (snd.comp hC)))
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hpar hpair)
    (primrec_sourceTest.comp hz)) (primrec_targetTest.comp hz)) hmem).of_eq fun _ => rfl

end Computability

end LowDimensionalTopology.Exact
