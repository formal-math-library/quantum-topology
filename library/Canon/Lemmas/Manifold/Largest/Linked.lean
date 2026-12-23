/-
Families of functions that are linked inside a set.
-/
import Canon.Lemmas.Manifold.Largest.Growth

/-!
# Linked families and the set where they change

## Main results

* `Manifold.AreLinked.mono`: families that are linked inside a set are linked inside a larger one.
* `Manifold.AreLinked.eq_of_notMem`: they are equal outside the set.
* `Manifold.AreLinked.congr`: they may be changed outside the set.
-/

open Set Filter Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {N : ℕ}
  {U : Set M} {F F' G G' : M → Fin N → ℝ} {x : M}

/-- Appended zeros as an extension by zero. -/
theorem append_zero_eq_extend {N k : ℕ} (a : Fin N → ℝ) :
    Fin.append a (0 : Fin k → ℝ) = Function.extend (Fin.castAdd k) a 0 := by
  refine funext (Fin.addCases (fun i => ?_) fun i => ?_)
  · rw [Fin.append_left, (Fin.castAdd_injective N k).extend_apply]
  · have hi : ¬∃ v, Fin.castAdd k v = Fin.natAdd N i := fun ⟨v, hv⟩ => by
      have := congrArg Fin.val hv
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    rw [Fin.append_right, Function.extend_apply' _ _ _ hi]
    rfl

/-- Deformations and exchanges inside a set are such inside a larger set. -/
theorem AreJoined.mono {V : Set M} (hUV : U ⊆ V) (h : AreJoined I U F F') : AreJoined I V F F' :=
  Relation.EqvGen.mono (fun _ _ => Or.imp (fun ⟨K, hK, h⟩ => ⟨K, hK.trans hUV, h⟩)
    fun ⟨x, g, Q, c, a, χ, s₀, h⟩ => ⟨x, g, Q, c, a, χ, s₀,
      { h with mem := hUV h.mem, subset := h.subset.trans hUV }⟩) _ _ h

/-- Families that are linked inside a set are linked inside a larger set. -/
theorem AreLinked.mono {V : Set M} (hUV : U ⊆ V) (h : AreLinked I U F F') : AreLinked I V F F' :=
  Filter.Eventually.mono h fun _ => AreJoined.mono hUV

/-- Deformations and exchanges inside `U` change nothing outside. -/
theorem AreJoined.eq_of_notMem (h : AreJoined I U F F') (hx : x ∉ U) : F' x = F x := by
  induction h with
  | rel F F' h =>
    rcases h with ⟨K, hKU, -, hK, -⟩ | ⟨y, g, Q, c, a, χ, s₀, h⟩
    · exact hK x fun h => hx (hKU h)
    · rw [h.eq_add]
      dsimp only
      rw [image_eq_zero_of_notMem_tsupport fun h' => hx (h.subset h'), zero_smul, add_zero]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih'.trans ih

/-- Linked families are equal outside `U`. -/
theorem AreLinked.eq_of_notMem (h : AreLinked I U F F') (hx : x ∉ U) : F' x = F x := by
  obtain ⟨k, hk⟩ := h.exists
  funext i
  simpa using congrFun (hk.eq_of_notMem hx) (Fin.castAdd k i)

/-- A deformation inside the open set `U` is one of other families that agree with the given ones on
`U`. -/
theorem IsDeformation.congr (hU : IsOpen U) (h : IsDeformation I U G G') (hF : EqOn F G U)
    (hF' : EqOn F' G' U) (heq : ∀ y ∉ U, F' y = F y) : IsDeformation I U F F' := by
  obtain ⟨K, hKU, hK, h1, h2⟩ := h
  refine ⟨K, hKU, hK, fun y hy => ?_, fun y hy => ?_⟩
  · by_cases hyU : y ∈ U
    · rw [hF hyU, hF' hyU, h1 y hy]
    · exact heq y hyU
  have e := (hF.symm).eventuallyEq_of_mem (hU.mem_nhds (hKU hy))
  have e' := (hF'.symm).eventuallyEq_of_mem (hU.mem_nhds (hKU hy))
  obtain ⟨h3, h4, h5⟩ := h2 y hy
  exact ⟨h3.congr e, h4.congr e', fun s hs => (h5 s hs).congr ((e.const_smul (1 - s)).add
    (e'.const_smul s))⟩

/-- So is an exchange. -/
theorem IsExchange.congr (hU : IsOpen U) (h : IsExchange I U G G') (hF : EqOn F G U)
    (hF' : EqOn F' G' U) (heq : ∀ y ∉ U, F' y = F y) : IsExchange I U F F' := by
  obtain ⟨x, g, Q, c, a, χ, s₀, h⟩ := h
  have e {y} (hy : y ∈ U) := (hF.symm).eventuallyEq_of_mem (hU.mem_nhds hy)
  exact ⟨x, g, Q, c, a, χ, s₀, { h with
    eventually_eq := by
      filter_upwards [h.eventually_eq, e h.mem] with y hy hy' i hi
      rw [← hy', hF h.mem, hy i hi]
    eq_add := funext fun y => by
      by_cases hy : y ∈ U
      · rw [hF' hy, hF hy, h.eq_add]
      · rw [heq y hy, image_eq_zero_of_notMem_tsupport fun h' => hy (h.subset h'), zero_smul,
          add_zero]
    largest := by simpa only [hF h.mem] using h.largest
    lt_of_notMem := by simpa only [hF h.mem] using h.lt_of_notMem
    isLipschitzAt := fun y hy => (h.isLipschitzAt y hy).congr (e (h.subset hy))
    isIndependentAt := fun y hy s hs h' => (h.isIndependentAt y hy s hs h').congr
      ((e (h.subset hy)).add .rfl) }⟩

/-- Joined families may be changed outside the open set where they are joined. -/
theorem AreJoined.congr (hU : IsOpen U) (h : AreJoined I U G G') (hF : EqOn F G U)
    (hF' : EqOn F' G' U) (heq : ∀ y ∉ U, F' y = F y) : AreJoined I U F F' := by
  classical
  let φ (Ψ : M → Fin N → ℝ) : M → Fin N → ℝ := U.piecewise Ψ F
  have e : φ G = F := funext fun y => by
    by_cases hy : y ∈ U <;> simp [φ, hy, hF _]
  have e' : φ G' = F' := funext fun y => by
    by_cases hy : y ∈ U <;> simp [φ, hy, hF' _, heq]
  rw [← e, ← e']
  clear hF hF' e e'
  have h1 (Ψ) : EqOn (φ Ψ) Ψ U := piecewise_eqOn U Ψ F
  have h2 (Ψ Ψ') (y) (hy : y ∉ U) : φ Ψ' y = φ Ψ y := by simp [φ, hy]
  induction h with
  | rel Ψ Ψ' h => exact .rel _ _ (h.imp (·.congr hU (h1 Ψ) (h1 Ψ') (h2 Ψ Ψ'))
      (·.congr hU (h1 Ψ) (h1 Ψ') (h2 Ψ Ψ')))
  | refl Ψ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Linked families may be changed outside the open set where they are linked. -/
theorem AreLinked.congr (hU : IsOpen U) (h : AreLinked I U G G') (hF : EqOn F G U)
    (hF' : EqOn F' G' U) (heq : ∀ y ∉ U, F' y = F y) : AreLinked I U F F' :=
  Filter.Eventually.mono h fun _ h => h.congr hU (fun y hy => by simp only [hF hy])
    (fun y hy => by simp only [hF' hy]) fun y hy => by simp only [heq y hy]

end Manifold
