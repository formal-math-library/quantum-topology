/-
The symbol of a Vassiliev invariant of knots as a linear map onto the unframed weight systems.
-/
import Canon.Lemmas.Vassiliev.Fundamental.BraidValue
import Canon.Lemmas.Braid.MarkedWord.Symbol
import Canon.Lemmas.Braid.MarkedWord.FourTerm
import Canon.Lemmas.Vassiliev.ResolutionSum
import Canon.Lemmas.Vassiliev.Bridge
import Canon.Lemmas.Vassiliev.OneTerm
import Canon.Lemmas.Vassiliev.SingularAlexanderChord
import Canon.Lemmas.StrandChord.MarkovExists
import Canon.ChordDiagram.WeightSystem
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The symbol map

The symbol of a Vassiliev invariant of knots is computed on braids: by the theorems of Alexander
and Markov an invariant of knots is a function of braids that is invariant under Markov moves,
and a singular knot is the closure of a marked braid word, so that the value of the invariant on
a singular knot is an alternating sum of the function of braids over a marked word.

* `Vassiliev.braidSymbol d f`: the function on the chord diagrams of order `d` given by the
  alternating sums of a function `f` of braids over marked words with `d` marks.
* `Vassiliev.isSymbol_braidSymbol`: for a Vassiliev invariant `v` of order at most `d` it is the
  symbol of `v` in order `d`.
* `Vassiliev.braidSymbol_mem_unframedWeightSystem`: that symbol is an unframed weight system.
* `Vassiliev.symbolMap`, `Vassiliev.ker_symbolMap`, `Vassiliev.injective_symbolMap_zero`: the
  symbol in order `d` as a linear map; in order `n + 1` its kernel consists of the invariants of
  order at most `n`, and in order `0` it is injective.
* `Vassiliev.surjective_symbolMap`, `Vassiliev.exists_linearEquiv_isSymbol`: over a commutative
  ring that contains the rational numbers the symbol map is surjective, by
  `Braid.MarkedWord.exists_markovFunction`, and so induces linear isomorphisms of the graded
  pieces of the Vassiliev invariants onto the unframed weight systems.
-/

open scoped Manifold ContDiff

namespace Vassiliev

open Knot Braid Braid.MarkedWord

variable {A : Type*} [AddCommGroup A] {d : ℕ}

/-! ### The symbol of a function of braids -/

/-- The symbol in order `d` of a function `f` of braids: its value at a chord diagram of order
`d` on one circle is the alternating sum of `f` over a marked braid word with `d` marks whose
strands form one cycle and whose closure has that chord diagram. -/
noncomputable def braidSymbol (d : ℕ) (f : (Σ n, BraidGroup n) → A)
    (D : {D : ChordDiagram.OnCircles 1 // D.order = d}) : A :=
  (exists_chordDiagramFrom_eq D.1 D.2).choose_spec.choose.altSum fun u =>
    f ⟨(exists_chordDiagramFrom_eq D.1 D.2).choose,
      BraidGroup.mk (exists_chordDiagramFrom_eq D.1 D.2).choose (FreeGroup.mk u)⟩

/-- The value of the symbol of a function of braids at a chord diagram is the alternating sum of
the function over some marked word with one cycle whose closure has that chord diagram. -/
theorem exists_braidSymbol_eq (f : (Σ n, BraidGroup n) → A)
    (D : {D : ChordDiagram.OnCircles 1 // D.order = d}) :
    ∃ (n : ℕ) (w : MarkedWord n d) (x₀ : Fin n), w.IsMarked ∧ (∀ x, w.perm.SameCycle x₀ x) ∧
      w.chordDiagramFrom x₀ = D.1 ∧
      braidSymbol d f D = w.altSum fun u => f ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩ := by
  obtain ⟨x₀, hw, hx, hD⟩ := (exists_chordDiagramFrom_eq D.1 D.2).choose_spec.choose_spec
  exact ⟨_, _, x₀, hw, hx, hD, rfl⟩

/-- The symbol is well defined: let `f` be a function of braids that is invariant under Markov
moves and whose alternating sums over the marked words with one cycle and more than `d` marks
vanish. Then the alternating sum of `f` over every marked word with one cycle and `d` marks is
the value of the symbol of `f` at the chord diagram of the closure of the word. -/
theorem altSum_eq_braidSymbol {f : (Σ n, BraidGroup n) → A}
    (hf : ∀ x y, MarkovEquiv x y → f x = f y)
    (hvan : ∀ (n k : ℕ) (w : MarkedWord n k) (x₀ : Fin n), w.IsMarked →
      (∀ x, w.perm.SameCycle x₀ x) → d < k →
        w.altSum (fun u => f ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩) = 0)
    {n : ℕ} (w : MarkedWord n d) (x₀ : Fin n) (hw : w.IsMarked)
    (hx : ∀ x, w.perm.SameCycle x₀ x) (h : (w.chordDiagramFrom x₀).order = d) :
    w.altSum (fun u => f ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩) =
      braidSymbol d f ⟨w.chordDiagramFrom x₀, h⟩ := by
  obtain ⟨n', w', x₀', hw', hx', hD, heq⟩ := exists_braidSymbol_eq f ⟨w.chordDiagramFrom x₀, h⟩
  rw [heq]
  exact altSum_eq_of_chordDiagramFrom_eq d f hf hvan w w' hw hw' x₀ x₀' hx hx' hD.symm

/-- The alternating sum over a marked word of a sum of two functions. -/
theorem altSum_add' {n k : ℕ} (f g : List (Fin (n - 1) × Bool) → A) (w : MarkedWord n k) :
    w.altSum (fun u => f u + g u) = w.altSum f + w.altSum g := by
  unfold altSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ε _ => smul_add _ _ _

/-- The alternating sum over a marked word of a multiple of a function. -/
theorem altSum_smul' {R : Type*} [Monoid R] [DistribMulAction R A] {n k : ℕ} (c : R)
    (f : List (Fin (n - 1) × Bool) → A) (w : MarkedWord n k) :
    w.altSum (fun u => c • f u) = c • w.altSum f := by
  unfold altSum
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun ε _ => (smul_comm _ _ _).symm

/-- The symbol of a sum of two functions of braids. -/
theorem braidSymbol_add (f g : (Σ n, BraidGroup n) → A) :
    braidSymbol d (f + g) = braidSymbol d f + braidSymbol d g := by
  funext D
  exact altSum_add' _ _ _

/-- The symbol of a multiple of a function of braids. -/
theorem braidSymbol_smul {R : Type*} [Monoid R] [DistribMulAction R A] (c : R)
    (f : (Σ n, BraidGroup n) → A) : braidSymbol d (c • f) = c • braidSymbol d f := by
  funext D
  exact altSum_smul' c _ _

/-! ### Sums over resolutions and alternating sums over marked words -/

/-- The alternating sum of a function of knots over a family of knots that are closures of the
braid words of a marked word is the alternating sum over the marked word of every function of
braid words that gives the value of the function of knots on the closures. -/
theorem sum_eq_altSum {n k : ℕ} {w : MarkedWord n k}
    {T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hcl : ∀ ε, IsClosure (BraidGroup.mk n (FreeGroup.mk (w.resolve ε))) (T ε))
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    {g : List (Fin (n - 1) × Bool) → A}
    (hg : ∀ u L, IsClosure (BraidGroup.mk n (FreeGroup.mk u)) L → v L = g u) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) =
      w.altSum g := by
  unfold altSum
  exact Finset.sum_congr rfl fun ε _ => by rw [hg _ _ (hcl ε)]

/-! ### The symbol of a Vassiliev invariant -/

/-- The symbol of the braid function of a Vassiliev invariant `v` of knots of order at most `d`
is the symbol of `v` in order `d`. -/
theorem isSymbol_braidSymbol
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Link.IsVassilievOfOrderLE d v) :
    IsSymbol d v (braidSymbol d (braidVal v)) := by
  intro D
  refine ⟨D.2.symm ▸ hv, fun k K T hKD hT => ?_⟩
  have hk : k = d := by rw [← D.2, ← hKD, MarkedSingularLink.order_chordDiagram]
  subst hk
  obtain ⟨T', n, w, k₀, hT', hw, hcyc, hD, hcl⟩ :=
    exists_markedWord_chordDiagram_of_knot K
  have hord : (w.chordDiagramFrom k₀).order = k := by
    rw [hD]
    exact MarkedSingularLink.order_chordDiagram K
  rw [sum_eq_of_isPositiveResolution K hT hT' v hv.1,
    sum_eq_altSum hcl (g := fun u => braidVal v ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩)
      fun u L hL => (braidVal_eq hv.1 hL).symm,
    altSum_eq_braidSymbol (fun x y h => braidVal_eq_of_markovEquiv hv.1 h)
      (fun n k w x₀ hw hx hdk => altSum_braidVal_eq_zero hv w hw x₀ hx hdk) w k₀ hw hcyc hord]
  congr 1
  exact Subtype.ext (hD.trans hKD)

/-- The symbol of a Vassiliev invariant of knots of order at most `d` vanishes on the chord
diagrams of order `d` with an isolated chord. -/
theorem braidSymbol_eq_zero_of_hasIsolatedChord
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Link.IsVassilievOfOrderLE d v) (D : {D : ChordDiagram.OnCircles 1 // D.order = d})
    (hD : D.1.HasIsolatedChord) : braidSymbol d (braidVal v) D = 0 := by
  obtain ⟨n, w, x₀, hw, hx, hwD, -⟩ := exists_braidSymbol_eq (braidVal v) D
  obtain ⟨κ, a, b, hab, hκ, hDe, -⟩ := MarkedWord.exists_isSingCurve.{0} w hw x₀ hx
  have hK : (hκ.singularLink hab).chordDiagram = D.1 :=
    (hκ.chordDiagram_singularLink hab).trans (hDe.trans hwD)
  obtain ⟨T, -, -, -, hT, -⟩ := exists_markedWord_chordDiagram_of_knot (hκ.singularLink hab)
  have h1 := (isSymbol_braidSymbol hv D).2 d _ T hK hT
  have h2 : IsSymbolAt v D.1 0 :=
    isSymbolAt_zero_of_cornerSum_eq_zero D.2 hD hv fun a b X j₀ hab hX hj =>
      cornerSum_eq_zero_of_isIsolatedChord (isIsotopyInvariant_curveVal hv.1)
        (hasOrderLE_curveVal hv) hab hX hj one_pos (by norm_num)
  exact h1.symm.trans (h2.2 d _ T hK hT)

/-- A Vassiliev invariant of knots of order at most `n + 1` whose symbol in order `n + 1`
vanishes has order at most `n`. -/
theorem isVassilievOfOrderLE_of_braidSymbol_eq_zero {n : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Link.IsVassilievOfOrderLE (n + 1) v) (h0 : braidSymbol (n + 1) (braidVal v) = 0) :
    Link.IsVassilievOfOrderLE n v := by
  refine ⟨hv.1, fun k K T hk hT => ?_⟩
  rcases (Nat.succ_le_of_lt hk).eq_or_lt with rfl | hk'
  · obtain ⟨T', m, w, k₀, hT', hw, hcyc, hD, hcl⟩ :=
    exists_markedWord_chordDiagram_of_knot K
    have hord : (w.chordDiagramFrom k₀).order = n + 1 := by
      rw [hD]
      exact MarkedSingularLink.order_chordDiagram K
    have hsum : ∑ ε : Fin (n + 1) → Bool,
        (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T' ε) = 0 := by
      rw [sum_eq_altSum hcl (g := fun u => braidVal v ⟨m, BraidGroup.mk m (FreeGroup.mk u)⟩)
          fun u L hL => (braidVal_eq hv.1 hL).symm,
        altSum_eq_braidSymbol (fun x y h => braidVal_eq_of_markovEquiv hv.1 h)
          (fun n k w x₀ hw hx hdk => altSum_braidVal_eq_zero hv w hw x₀ hx hdk) w k₀ hw hcyc hord,
        h0]
      rfl
    obtain ⟨F, hF, -, hc⟩ := hT'
    exact sum_resolution_eq_zero_of_sum_resolution_eq_zero K ⟨F, hF, hc⟩ hT v hv.1 hsum
  · exact hv.2 k K T hk' hT

/-- The knot function of a function of braids that is invariant under Markov moves and whose
alternating sums over the marked words with one cycle and more than `d` marks vanish is a
Vassiliev invariant of order at most `d`. -/
theorem isVassilievOfOrderLE_knotVal {f : (Σ n, BraidGroup n) → A}
    (hf : ∀ x y, MarkovEquiv x y → f x = f y)
    (hvan : ∀ (n k : ℕ) (w : MarkedWord n k) (x₀ : Fin n), w.IsMarked →
      (∀ x, w.perm.SameCycle x₀ x) → d < k →
        w.altSum (fun u => f ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩) = 0) :
    Link.IsVassilievOfOrderLE d (knotVal f) := by
  have hinv : ∀ L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.IsotopicB L' → knotVal f L = knotVal f L' :=
    fun _ _ h => knotVal_eq_of_isotopic hf h
  refine ⟨hinv, fun k K T hk hT => ?_⟩
  obtain ⟨T', m, w, k₀, hT', hw, hcyc, -, hcl⟩ :=
    exists_markedWord_chordDiagram_of_knot K
  have hsum : ∑ ε : Fin k → Bool,
      (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • knotVal f (T' ε) = 0 := by
    rw [sum_eq_altSum hcl (g := fun u => f ⟨m, BraidGroup.mk m (FreeGroup.mk u)⟩)
      fun u L hL => knotVal_eq hf hL]
    exact hvan m k w k₀ hw hcyc hk
  obtain ⟨F, hF, -, hc⟩ := hT'
  exact sum_resolution_eq_zero_of_sum_resolution_eq_zero K ⟨F, hF, hc⟩ hT _ hinv hsum

/-- The symbol in order `n + 1` of a Vassiliev invariant of knots of order at most `n`
vanishes. -/
theorem braidSymbol_eq_zero_of_isVassilievOfOrderLE {n : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Link.IsVassilievOfOrderLE n v) : braidSymbol (n + 1) (braidVal v) = 0 := by
  funext D
  obtain ⟨m, w, x₀, hw, hx, -, heq⟩ := exists_braidSymbol_eq (braidVal v) D
  rw [heq]
  exact altSum_braidVal_eq_zero hv w hw x₀ hx n.lt_succ_self

/-- A Vassiliev invariant of knots of order at most `0` whose symbol in order `0` vanishes is
zero. -/
theorem eq_zero_of_braidSymbol_eq_zero
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Link.IsVassilievOfOrderLE 0 v)
    (h0 : braidSymbol 0 (braidVal v) = 0) : v = 0 := by
  funext L
  obtain ⟨n, β, hβ⟩ := exists_isClosure_knot L
  obtain ⟨u, L', rfl, ⟨f, hf⟩, hiso⟩ := id hβ
  set w : MarkedWord n 0 := u.map fun l => (l.1, Sum.inl l.2) with hwdef
  have hres : ∀ ε, w.resolve ε = u := by
    intro ε
    simp [hwdef, resolve, List.map_map, Function.comp_def]
  have hw : w.IsMarked := fun j => j.elim0
  have hperm : w.perm = strandPerm u := by
    unfold perm top
    rw [hres]
  have hcyc : ∀ x, w.perm.SameCycle (f 0) x := by
    intro x
    rw [hperm]
    obtain ⟨c, hc, -⟩ := hf.1 x
    rwa [Subsingleton.elim c 0] at hc
  have hord : (w.chordDiagramFrom (f 0)).order = 0 := ChordDiagram.order_ofEndpoints _
  have h1 := altSum_eq_braidSymbol (fun x y h => braidVal_eq_of_markovEquiv hv.1 h)
    (fun n k w x₀ hw hx hdk => altSum_braidVal_eq_zero hv w hw x₀ hx hdk) w (f 0) hw hcyc hord
  rw [h0] at h1
  unfold altSum at h1
  rw [Fintype.sum_unique, hres] at h1
  have h2 : braidVal v ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩ = 0 := by simpa using h1
  rw [← braidVal_eq hv.1 hβ]
  exact h2

/-- The symbol of the braid function of the knot function of a function of braids that is
invariant under Markov moves is given by the alternating sums of the function. -/
theorem braidSymbol_braidVal_knotVal {f : (Σ n, BraidGroup n) → A}
    (hf : ∀ x y, MarkovEquiv x y → f x = f y)
    (W : {D : ChordDiagram.OnCircles 1 // D.order = d} → A)
    (hW : ∀ (n : ℕ) (w : MarkedWord n d) (x₀ : Fin n), w.IsMarked →
      (∀ x, w.perm.SameCycle x₀ x) → ∀ h : (w.chordDiagramFrom x₀).order = d,
      w.altSum (fun u => f ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩) =
        W ⟨w.chordDiagramFrom x₀, h⟩) :
    braidSymbol d (braidVal (knotVal f)) = W := by
  funext D
  obtain ⟨m, w, x₀, hw, hx, hD, heq⟩ := exists_braidSymbol_eq (braidVal (knotVal f)) D
  rw [heq, altSum_braidVal_knotVal hf w hw x₀ hx, hW m w x₀ hw hx (hD ▸ D.2)]
  congr 1
  exact Subtype.ext hD

/-! ### The symbol as a linear map -/

section Linear

variable {R : Type*} [CommRing R]

/-- The symbol of a Vassiliev invariant of knots of order at most `d` is an unframed weight
system of order `d`. -/
theorem braidSymbol_mem_unframedWeightSystem
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → R}
    (hv : Link.IsVassilievOfOrderLE d v) :
    braidSymbol d (braidVal v) ∈ ChordDiagram.unframedWeightSystem R d :=
  ⟨mem_weightSystem_of_altSum d (braidVal v) _ fun _ w x₀ hw hx h =>
      altSum_eq_braidSymbol (fun _ _ h => braidVal_eq_of_markovEquiv hv.1 h)
        (fun _ _ w x₀ hw hx hdk => altSum_braidVal_eq_zero hv w hw x₀ hx hdk) w x₀ hw hx h,
    fun D hD => braidSymbol_eq_zero_of_hasIsolatedChord hv D hD⟩

/-- The symbol in order `d`, as a linear map from the Vassiliev invariants of knots of order at
most `d` to the unframed weight systems of order `d`. -/
noncomputable def symbolMap (d : ℕ) :
    ↥(invariantsOfOrderLE R 1 d) →ₗ[R] ↥(ChordDiagram.unframedWeightSystem R d) where
  toFun v := ⟨braidSymbol d (braidVal v.1), braidSymbol_mem_unframedWeightSystem v.2⟩
  map_add' v v' := Subtype.ext <| by
    show braidSymbol d (braidVal (v.1 + v'.1)) =
      braidSymbol d (braidVal v.1) + braidSymbol d (braidVal v'.1)
    rw [← braidSymbol_add]
    exact congrArg _ (funext fun x => braidVal_add v.1 v'.1 x)
  map_smul' c v := Subtype.ext <| by
    show braidSymbol d (braidVal (c • v.1)) = c • braidSymbol d (braidVal v.1)
    rw [← braidSymbol_smul]
    exact congrArg _ (funext fun x => braidVal_smul c v.1 x)

/-- The symbol map sends an invariant to its symbol. -/
theorem isSymbol_symbolMap (v : ↥(invariantsOfOrderLE R 1 d)) :
    IsSymbol d v.1 (symbolMap d v).1 :=
  isSymbol_braidSymbol v.2

/-- The kernel of the symbol map in order `n + 1` consists of the invariants of order at most
`n`. -/
theorem ker_symbolMap (n : ℕ) :
    LinearMap.ker (symbolMap (R := R) (n + 1)) =
      (invariantsOfOrderLE R 1 n).submoduleOf (invariantsOfOrderLE R 1 (n + 1)) := by
  ext v
  rw [LinearMap.mem_ker, Subtype.ext_iff]
  exact ⟨fun h => isVassilievOfOrderLE_of_braidSymbol_eq_zero v.2 h,
    fun h => braidSymbol_eq_zero_of_isVassilievOfOrderLE h⟩

/-- The symbol map in order `0` is injective. -/
theorem injective_symbolMap_zero : Function.Injective (symbolMap (R := R) 0) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker, Subtype.ext_iff] at hv
  exact Subtype.ext (eq_zero_of_braidSymbol_eq_zero v.2 hv)

variable [Algebra ℚ R]

/-- Over a commutative ring that contains the rational numbers the symbol map is surjective:
every unframed weight system is the symbol of a Vassiliev invariant, the knot function of a
function of braids that is invariant under the Markov moves and whose alternating sums over
marked words are the values of the weight system. -/
theorem surjective_symbolMap (d : ℕ) : Function.Surjective (symbolMap (R := R) d) := by
  intro W
  obtain ⟨f, hf, hfw⟩ := Braid.MarkedWord.exists_markovFunction R d W
  have hv : Link.IsVassilievOfOrderLE d (knotVal f) :=
    isVassilievOfOrderLE_knotVal hf fun n k w x₀ hw hx hdk => (hfw n k w x₀ hw hx).1 hdk
  exact ⟨⟨knotVal f, hv⟩, Subtype.ext
    (braidSymbol_braidVal_knotVal hf W.1 fun n w x₀ hw hx h => (hfw n d w x₀ hw hx).2 h)⟩

/-- Over a commutative ring that contains the rational numbers the symbol identifies the
Vassiliev invariants of knots of order at most `0` with the unframed weight systems of order
`0`, and the quotient of the invariants of order at most `n + 1` by those of order at most `n`
with the unframed weight systems of order `n + 1`. -/
theorem exists_linearEquiv_isSymbol :
    (∃ e : ↥(invariantsOfOrderLE R 1 0) ≃ₗ[R] ↥(ChordDiagram.unframedWeightSystem R 0),
      ∀ v : ↥(invariantsOfOrderLE R 1 0), IsSymbol 0 v.1 (e v).1) ∧
    ∀ n : ℕ, ∃ e : (↥(invariantsOfOrderLE R 1 (n + 1)) ⧸
        (invariantsOfOrderLE R 1 n).submoduleOf (invariantsOfOrderLE R 1 (n + 1))) ≃ₗ[R]
          ↥(ChordDiagram.unframedWeightSystem R (n + 1)),
      ∀ v : ↥(invariantsOfOrderLE R 1 (n + 1)),
        IsSymbol (n + 1) v.1 (e (Submodule.Quotient.mk v)).1 := by
  refine ⟨⟨LinearEquiv.ofBijective (symbolMap (R := R) 0)
    ⟨injective_symbolMap_zero, surjective_symbolMap 0⟩,
    fun v => isSymbol_symbolMap v⟩, fun n => ?_⟩
  have hker := ker_symbolMap (R := R) n
  have hsurj := surjective_symbolMap (R := R) (n + 1)
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((symbolMap (R := R) (n + 1)).quotKerEquivOfSurjective hsurj),
    fun v => isSymbol_symbolMap v⟩

end Linear

end Vassiliev
