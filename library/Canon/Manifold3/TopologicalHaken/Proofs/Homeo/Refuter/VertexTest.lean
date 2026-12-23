/-
The test of the vertices of a code from tests of the kinds.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.AllMirrors
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CodeTable
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.PieceTorsion
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.SplitRefuter

/-!
# The test of the vertices of a code

A test of a kind of vertex proves that the words of the ends are injective marks and, once the
even part is free of torsion, that the vertex is standard with the data of its kind and has all
its mirrors with their places.  Kinds are joined by sums, and a code passes when each vertex
passes its test.  A passing code of a piece therefore has marks with all that the table and the
choices ask.

## Main definitions

* `LowDimensionalTopology.Refuter.IsTestedVertex`, `LowDimensionalTopology.Refuter.KindTest`.
* `LowDimensionalTopology.Refuter.KindTest.sum`, `LowDimensionalTopology.Refuter.KindTest.vertexTest`.

## Main results

* `LowDimensionalTopology.Refuter.KindTest.exists_marks`, `LowDimensionalTopology.Refuter.KindTest.primrec_vertexTest`.
-/

open LowDimensionalTopology.GraphSystems

noncomputable section

namespace LowDimensionalTopology

/-- The groups of the vertices of a code with marks embed in its group. -/
theorem MarkedCode.HasMarks.incl_injective {c : MarkedCode}
    {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.toGraphCode.vertex e.1))} (hm : c.HasMarks m)
    (hwf : c.isWellFormed = true) (v : Fin c.toGraphCode.numVertices) :
    Function.Injective (c.toGraphCode.incl v) := by
  have hg := (MarkedCode.isWellFormed_iff.1 hwf).1
  obtain ⟨Γ, M, -⟩ := GraphCode.exists_marking hg (hm.isGlued hwf)
  obtain ⟨Φ, hΦ, -⟩ := M.exists_mulEquiv hg
  intro a b h
  have h1 := congrArg Φ h
  rw [hΦ, hΦ] at h1
  exact (M.grpEquiv v).injective (Γ.vert_injective _ h1)

namespace Refuter

/-- **What a test of a vertex proves.** -/
structure IsTestedVertex (c : PieceCode)
    (χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
    (m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1)))
    (v : Fin c.1.toGraphCode.numVertices) : Prop where
  /-- The vertex with its glued ends is standard. -/
  standard : IsStandardVertex (c.gluedVertex χ m v) (c.isSmall v = true)
  /-- The fibre and the end of Klein type are as listed. -/
  kindData : c.HasKindData m v
  /-- A cusp is a mirrored cusp whose even elements form the end. -/
  cusp : c.isCusp v = true → ∃ ι r, m (v, 0) = .inl ι ∧
    Function.Injective ι ∧ Fibred.IsMirroredCusp ι.range r ∧
      ∀ x, (c.markedVertex χ m v).parity x = 1 ↔ x ∈ ι.range
  /-- Off the cusps every reflection is listed or in an annular end. -/
  allMirrors : c.isCusp v = false → HasAllMirrors (c.markedVertex χ m v)
  /-- Off the cusps the reflections centralised by surfaces have places. -/
  mirrorPlaces : c.isCusp v = false → HasMirrorPlaces (c.markedVertex χ m v)
  /-- A vertex without glued ends and odd elements has no normal commutative subgroup. -/
  closedVertex : (∀ e ∈ (c.markedVertex χ m v).ends, e ∉ c.1.gluedEnds) →
    (c.markedVertex χ m v).parity = 1 →
    ∀ A : Subgroup (listedGroup (c.1.toGraphCode.vertex v)), (∀ a ∈ A, ∀ g, g * a * g⁻¹ ∈ A) →
      (∀ a ∈ A, ∀ b ∈ A, Commute a b) → A = ⊥
  /-- A vertex without glued ends has no two odd involutions with a product that all elements
  keep up to inversion. -/
  invertedPair : (∀ e ∈ (c.markedVertex χ m v).ends, e ∉ c.1.gluedEnds) → ∀ r r',
    r * r = 1 → (c.markedVertex χ m v).parity r ≠ 1 →
    r' * r' = 1 → (c.markedVertex χ m v).parity r' ≠ 1 →
    (∀ g, g * (r * r') * g⁻¹ = r * r' ∨ g * (r * r') * g⁻¹ = (r * r')⁻¹) → r = r'

/-- **A test of the vertices of one kind.** -/
structure KindTest (τ : Type) [Primcodable τ] where
  /-- The test of a vertex with a certificate. -/
  test : PieceCode → ℕ → τ → Bool
  /-- The test is primitive recursive. -/
  primrec_test : Primrec fun q : (PieceCode × ℕ) × τ => test q.1.1 q.1.2 q.2
  /-- The words of the ends of a passing vertex are injective marks. -/
  exists_mark : ∀ (c : PieceCode) (v : Fin c.1.toGraphCode.numVertices) (κ : τ),
    c.isStandard = true → test c v κ = true → ∀ i < c.1.numEnds v,
      ∃ m : MarkedEnd (listedGroup (c.1.toGraphCode.vertex v)),
        MarkedCode.IsMarkOf _ (c.1.endWords (v, i)) m ∧ m.Injective
  /-- A passing vertex with an even part free of torsion is tested. -/
  sound : ∀ (c : PieceCode)
    (χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
    (m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1)))
    (v : Fin c.1.toGraphCode.numVertices) (κ : τ),
    c.isStandard = true → IsCodeParity c χ → c.1.HasMarks m →
    (∀ a, (c.markedVertex χ m v).parity a = 1 → IsOfFinOrder a → a = 1) →
      test c v κ = true → IsTestedVertex c χ m v

namespace KindTest

variable {τ τ' : Type} [Primcodable τ] [Primcodable τ']

/-- Two kinds as one. -/
def sum (T : KindTest τ) (U : KindTest τ') : KindTest (τ ⊕ τ') where
  test c v κ := κ.elim (T.test c v) (U.test c v)
  primrec_test := (Primrec.sumCasesOn Primrec.snd
      (T.primrec_test.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
      (U.primrec_test.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂).of_eq
    fun q => by cases q.2 <;> rfl
  exists_mark c v κ := κ.casesOn (T.exists_mark c v) (U.exists_mark c v)
  sound c χ m v κ := κ.casesOn (T.sound c χ m v) (U.sound c χ m v)

variable (T : KindTest τ)

/-- **The test of all vertices**: each passes with its certificate. -/
def vertexTest (c : PieceCode) (κs : List τ) : Bool :=
  (List.range c.1.toGraphCode.numVertices).all fun v =>
    (κs[v]?).elim false (T.test c v)

/-- A passing code has a passing certificate at each vertex. -/
theorem exists_test_of_vertexTest {c : PieceCode} {κs : List τ}
    (h : T.vertexTest c κs = true) (v : Fin c.1.toGraphCode.numVertices) :
    ∃ κ, T.test c v κ = true := by
  simp only [vertexTest, List.all_eq_true, List.mem_range] at h
  specialize h v v.2
  rcases hv : κs[(v : ℕ)]? with _ | κ
  · rw [hv] at h; simp at h
  · exact ⟨κ, by rw [hv] at h; exact h⟩

/-- A test with one certificate at each place is primitive recursive. -/
theorem primrec_all_certified {α σ : Type} [Primcodable α] [Primcodable σ] {n : α → ℕ}
    {f : α → ℕ → σ → Bool} (hn : Primrec n)
    (hf : Primrec fun q : (α × ℕ) × σ => f q.1.1 q.1.2 q.2) :
    Primrec₂ fun (a : α) (κs : List σ) =>
      (List.range (n a)).all fun v => (κs[v]?).elim false (f a v) := by
  have hget : Primrec fun z : (α × List σ) × ℕ => z.1.2[z.2]? :=
    Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have htest : Primrec₂ fun (z : (α × List σ) × ℕ) (κ : σ) => f z.1.1 z.2 κ :=
    (hf.comp ((((Primrec.fst.comp Primrec.fst).comp Primrec.fst).pair
      (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)).to₂
  have h : Primrec fun z : (α × List σ) × ℕ => (z.1.2[z.2]?).elim false (f z.1.1 z.2) :=
    (Primrec.option_casesOn hget (Primrec.const false) htest).of_eq fun z => by
      cases z.1.2[z.2]? <;> rfl
  exact (NormalSurfaces.Conjugacy.primrec_all_range (hn.comp Primrec.fst) h.to₂).to₂

/-- The test of all vertices is primitive recursive. -/
theorem primrec_vertexTest : Primrec₂ T.vertexTest :=
  primrec_all_certified (α := PieceCode) (n := fun c => c.1.toGraphCode.numVertices) (f := T.test)
    (GraphCode.primrec_numVertices.comp (MarkedCode.primrec_toGraphCode.comp Primrec.fst))
    T.primrec_test

/-- **A passing code of a piece has marks with standard vertices, the data of the kinds, mirrored
cusps and all mirrors.** -/
theorem exists_marks {x : PieceInput} {c : PieceCode} {t : PresentedCert} (hx : IsPiece x)
    (hc : c.isStandard = true) (hpres : presentedTest x c t = true)
    {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
    (hχ : IsCodeParity c χ) {κs : List τ} (h : T.vertexTest c κs = true) :
    ∃ m, c.1.HasMarks m ∧ ∀ v, IsTestedVertex c χ m v := by
  classical
  have hex : ∀ e : ℕ × ℕ, ∃ m : MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1)),
      e.2 < c.1.numEnds e.1 → MarkedCode.IsMarkOf _ (c.1.endWords e) m ∧ m.Injective := by
    rintro ⟨v, i⟩
    by_cases hi : i < c.1.numEnds v
    · have hv : v < c.1.toGraphCode.numVertices := by
        by_contra hv
        have hlen : c.1.1.length ≤ v := by
          simpa [GraphCode.numVertices, MarkedCode.toGraphCode] using hv
        simp [MarkedCode.numEnds, List.getElem?_eq_none hlen] at hi
      obtain ⟨κ, hκ⟩ := T.exists_test_of_vertexTest h ⟨v, hv⟩
      exact (T.exists_mark c ⟨v, hv⟩ κ hc hκ i hi).imp fun m hm _ => hm
    · exact ⟨.inl 1, fun h' => absurd h' hi⟩
  choose m hm using hex
  refine ⟨m, hm, fun v => ?_⟩
  obtain ⟨κ, hκ⟩ := T.exists_test_of_vertexTest h v
  refine T.sound c χ m v κ hc hχ hm (fun a ha hfin => ?_) hκ
  refine (MarkedCode.HasMarks.incl_injective hm (PieceCode.isStandard_iff.1 hc).1 v) ?_
  rw [map_one]
  exact eq_one_of_isOfFinOrder_of_presentedTest hx hpres hχ ha
    ((c.1.toGraphCode.incl v).isOfFinOrder hfin)

end KindTest

/-- A passing code of a piece has cusps as the table asks. -/
theorem hasCusps_of_isTestedVertex {c : PieceCode}
    {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
    {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))}
    (h : ∀ v, IsTestedVertex c χ m v) : c.HasCusps χ m :=
  fun v hv => (h v).cusp hv


end Refuter

end LowDimensionalTopology
