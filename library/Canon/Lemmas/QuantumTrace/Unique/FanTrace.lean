/-
The value of a quantum trace on a fan of corner arcs of a triangle.
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcSingle
import Canon.Lemmas.QuantumTrace.Unique.ArcPeel

/-!
# The value of a quantum trace on a fan

A fan of corner arcs of a triangle leaves the side `l`, some of its arcs to the side `l + 2` and
the others to the side `l + 1`, at constant heights.  Its class in the coarse stated skein algebra
is the product of the classes of its arcs, the highest first, so a quantum trace, a homomorphism
on the opposite algebra, sends it to the product of the corner values of its arcs, the lowest
first: the element `Skein.IsQuantumTrace.fanValue`.

## Main results

* `Skein.arcSystemTangle_comp_equiv`: the stated tangle of an arc system does not depend on the
  order in which the arcs are listed.
* `Skein.IsQuantumTrace.apply_mk_arcSystemTangle_corner`: the value of a quantum trace on one
  corner arc of a triangle.
* `Skein.IsQuantumTrace.apply_mk_arcSystemTangle_fan`: the value of a quantum trace on a fan.
-/

open scoped Manifold ContDiff
open MulOpposite Set

universe u v t

noncomputable section

namespace Skein

section Reindex

variable {M : Type*} {L : Type*} {m : ℕ}

/-- The set swept out by a family of rectangles does not depend on the order of the family. -/
theorem arcBandSet_comp_equiv (a : Fin m → ℝ × ℝ → M) (e : Fin m ≃ Fin m) :
    arcBandSet (fun j => a (e j)) = arcBandSet a := by
  ext p
  simp only [arcBandSet, mem_iUnion]
  exact ⟨fun ⟨j, hj⟩ => ⟨e j, hj⟩, fun ⟨j, hj⟩ => ⟨e.symm j, by simpa using hj⟩⟩

/-- The ends of a family of rectangles with a given label do not depend on the order of the
family. -/
theorem bandEnds_comp_equiv (a : Fin m → ℝ × ℝ → M) (σ : Fin m → Bool → L) (e : Fin m ≃ Fin m)
    (l : L) : bandEnds (fun j => a (e j)) (fun j => σ (e j)) l = bandEnds a σ l := by
  ext p
  simp only [bandEnds, mem_ofPred_eq]
  exact ⟨fun ⟨j, hj⟩ => ⟨e j, hj⟩, fun ⟨j, hj⟩ => ⟨e.symm j, by simpa using hj⟩⟩

end Reindex

section ArcReindex

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {m : ℕ}
  {lam : Surface.IdealTriangulation S F E} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}

/-- The arcs of an arc system, listed in another order, are an arc system. -/
theorem IsArcSystem.comp_equiv (hx : IsArcSystem lam f x) (e : Fin m ≃ Fin m) :
    IsArcSystem lam (fun j => f (e j)) fun j => x (e j) :=
  ⟨fun j => hx.isFaceArc (e j),
    fun j j' hf τ hτ τ' hτ' h => e.injective (hx.disjoint (e j) (e j') hf τ hτ τ' hτ' h),
    fun j b => hx.collar (e j) b⟩

variable [ChartedSpace (EuclideanHalfSpace 2) S] {η : Fin m → ℝ → ℝ} {r : ℝ}

/-- Admissible heights stay admissible when the arcs are listed in another order. -/
theorem IsArcParam.comp_equiv (hη : IsArcParam lam f x η r) (e : Fin m ≃ Fin m) :
    IsArcParam lam (fun j => f (e j)) (fun j => x (e j)) (fun j => η (e j)) r :=
  ⟨fun j => hη.1 (e j), hη.2.1, hη.2.2.reindex (e := id) Function.injective_id e.injective⟩

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- **The stated tangle of an arc system does not depend on the order of its arcs.** -/
theorem arcSystemTangle_comp_equiv (hη : IsArcParam lam f x η r) (e : Fin m ≃ Fin m)
    (σ : Fin m → Bool → ℤˣ) :
    arcSystemTangle (hη.comp_equiv e) (fun j => σ (e j)) = arcSystemTangle hη σ := by
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · change bandSystemSet _ (fun j => arcBands lam f x η r (e j)) =
      bandSystemSet _ (arcBands lam f x η r)
    rw [bandSystemSet, bandSystemSet, arcBandSet_comp_equiv]
  · exact bandEnds_comp_equiv (arcBands lam f x η r) σ e l

/-- The stated tangle of an arc system without arcs is the empty tangle. -/
theorem arcSystemTangle_fin_zero {f : Fin 0 → F} {x : Fin 0 → ℝ → Fin 3 → ℝ}
    {η : Fin 0 → ℝ → ℝ} (hη : IsArcParam lam f x η r) (σ : Fin 0 → Bool → ℤˣ) :
    arcSystemTangle hη σ = StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ := by
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · exact (bandSystemSet_fin_zero_right _ _).trans (bandSet_fin_zero _)
  · exact bandEnds_fin_zero _ _ _

end ArcReindex

namespace IsQuantumTrace

variable {R : Type*} [CommRing R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}
  {T : Type u} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [IsManifold (𝓡∂ 2) ∞ T] {o₂ : Manifold.Orientation (𝓡∂ 2) T} {F₂ : Type v} {E₂ : Type t}
  [Fintype F₂] [Subsingleton F₂] {lam₂ : Surface.IdealTriangulation T F₂ E₂}

/-- **The value of a corner arc.**  In a triangle, a quantum trace sends the stated tangle of one
arc from the side `l` to the side `l + 2` (`κ = false`), respectively to the side `l + 1`
(`κ = true`), to the corner value of the Elementary Cases: the arc is read from the side `l` in
the first case and towards the side `l` in the second. -/
theorem apply_mk_arcSystemTangle_corner (hTr : IsQuantumTrace w Tr)
    (h₂ : lam₂.IsSmooth (𝓡∂ 2) o₂) (f₂ : F₂) (hinj : Function.Injective (lam₂.side f₂))
    (l : Fin 3) {y : Fin 1 → ℝ → Fin 3 → ℝ} (hy : IsArcSystem lam₂ (fun _ => f₂) y) (κ : Bool)
    (h0 : y 0 0 (l + 2) = 0) (h1 : y 0 1 ((if κ then l + 1 else l + 2) + 2) = 0)
    {η : Fin 1 → ℝ → ℝ} {r : ℝ} (hη : IsArcParam lam₂ (fun _ => f₂) y η r)
    (σ : Fin 1 → Bool → ℤˣ) :
    (Tr T o₂ F₂ E₂ lam₂ h₂ (op (CoarseStatedSkein.mk o₂ R _ (arcSystemTangle hη σ))) :
        ChekhovFock R w lam₂.side) =
      if κ then cornerValue w lam₂.side f₂ l (σ 0 true) (σ 0 false)
      else cornerValue w lam₂.side f₂ (l + 2) (σ 0 false) (σ 0 true) := by
  have hadd : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have hva := isVerticalArc_arcSystemTangle hy hη σ
  have hstart : lam₂.arcCurve f₂ (y 0) 0 ∈ lam₂.edgeSet (lam₂.side f₂ l) :=
    hy.arcCurve_mem_edgeSet (p := (0, false)) ⟨l, h0, rfl⟩
  cases κ
  · have h1' : y 0 1 (l + 2 + 2) = 0 := by simpa using h1
    have hend : lam₂.arcCurve f₂ (y 0) 1 ∈ lam₂.edgeSet (lam₂.side f₂ (l + 2)) :=
      hy.arcCurve_mem_edgeSet (p := (0, true)) ⟨l + 2, h1', rfl⟩
    refine hTr.2.2 T o₂ F₂ E₂ lam₂ h₂ f₂ hinj _ _
      ⟨_, _, _, _, l + 2, hva, Or.inl ⟨?_, hend, by simp⟩⟩
    rw [hadd]
    exact hstart
  · have h1' : y 0 1 (l + 1 + 2) = 0 := by simpa using h1
    have hend : lam₂.arcCurve f₂ (y 0) 1 ∈ lam₂.edgeSet (lam₂.side f₂ (l + 1)) :=
      hy.arcCurve_mem_edgeSet (p := (0, true)) ⟨l + 1, h1', rfl⟩
    exact hTr.2.2 T o₂ F₂ E₂ lam₂ h₂ f₂ hinj _ _
      ⟨_, _, _, _, l, hva.symm, Or.inl ⟨hend, hstart, by simp⟩⟩

/-- The value of a quantum trace on a fan whose arcs are listed by increasing height. -/
theorem apply_mk_arcSystemTangle_fan_finRange (hTr : IsQuantumTrace w Tr)
    (h₂ : lam₂.IsSmooth (𝓡∂ 2) o₂) (f₂ : F₂) (hinj : Function.Injective (lam₂.side f₂))
    (l : Fin 3) : ∀ {n : ℕ} {y : Fin n → ℝ → Fin 3 → ℝ}
      (_ : IsArcSystem lam₂ (fun _ => f₂) y) (κ : Fin n → Bool) (_ : ∀ i, y i 0 (l + 2) = 0)
      (_ : ∀ i, y i 1 ((if κ i then l + 1 else l + 2) + 2) = 0) {c : Fin n → ℝ} {r : ℝ}
      (hc : IsArcParam lam₂ (fun _ => f₂) y (fun i _ => c i) r) (_ : StrictMono c)
      (t s : Fin n → ℤˣ),
      (Tr T o₂ F₂ E₂ lam₂ h₂ (op (CoarseStatedSkein.mk o₂ R _
        (arcSystemTangle hc fun i b => if b then s i else t i))) : ChekhovFock R w lam₂.side) =
        fanValue (R := R) w lam₂.side f₂ l κ (List.finRange n) t s
  | 0, y, hy, κ, h0, h1, c, r, hc, hmono, t, s => by
    rw [arcSystemTangle_fin_zero hc]
    change ((Tr T o₂ F₂ E₂ lam₂ h₂ (op 1) : ↥(ChekhovFock.balanced w lam₂.side)) :
      ChekhovFock R w lam₂.side) = _
    rw [op_one, map_one]
    simp [fanValue]
  | n + 1, y, hy, κ, h0, h1, c, r, hc, hmono, t, s => by
    have hside : Function.Injective fun p : F₂ × Fin 3 => lam₂.side p.1 p.2 := by
      rintro ⟨f, k⟩ ⟨f', k'⟩ h
      obtain rfl := Subsingleton.elim f f₂
      obtain rfl := Subsingleton.elim f' f
      exact Prod.ext rfl (hinj h)
    have htop : ∀ j : Fin n, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
        c j.castSucc + r < c (Fin.last n) - r := by
      intro j τ _ τ' _
      have hlt : c j.castSucc < c (Fin.last n) := hmono (Fin.castSucc_lt_last j)
      have hsep := hc.two_mul_lt_abs_arcEndHeight_sub hside hy (p := (Fin.last n, false))
        (q := (j.castSucc, false)) (e := lam₂.side f₂ l)
        (fun h => (Fin.castSucc_lt_last j).ne (congrArg Prod.fst h).symm)
        ⟨l, h0 _, rfl⟩ ⟨l, h0 _, rfl⟩
      rw [arcEndHeight, arcEndHeight, abs_of_pos (sub_pos.2 hlt)] at hsep
      linarith
    have hIH := apply_mk_arcSystemTangle_fan_finRange hTr h₂ f₂ hinj l hy.castSucc.1
      (fun j => κ j.castSucc) (fun j => h0 j.castSucc) (fun j => h1 j.castSucc) hc.castSucc.1
      (hmono.comp Fin.strictMono_castSucc) (fun j => t j.castSucc) fun j => s j.castSucc
    have hlast := apply_mk_arcSystemTangle_corner hTr h₂ f₂ hinj l hy.castSucc.2
      (κ (Fin.last n)) (h0 _) (h1 _) hc.castSucc.2
      fun _ b => if b then s (Fin.last n) else t (Fin.last n)
    rw [mk_arcSystemTangle_eq_mul (w⁻¹ ^ 2) hc htop, op_mul, map_mul, MulMemClass.coe_mul]
    refine (congrArg₂ (· * ·) hIH hlast).trans ?_
    simp [fanValue, List.finRange_succ_last, List.map_append, List.prod_append,
      Function.comp_def]

/-- **The value of a fan.**  In a triangle, let an arc system consist of corner arcs that start
on the side `l` and end on the side `l + 2` (`κ i = false`) or `l + 1` (`κ i = true`), with
constant heights `c i`, and let `ord` list the arcs by increasing height.  A quantum trace sends
its stated tangle, with the states `t i` at the starts and `s i` at the ends, to
`fanValue w lam₂.side f₂ l κ ord t s`. -/
theorem apply_mk_arcSystemTangle_fan (hTr : IsQuantumTrace w Tr)
    (h₂ : lam₂.IsSmooth (𝓡∂ 2) o₂) (f₂ : F₂) (hinj : Function.Injective (lam₂.side f₂))
    (l : Fin 3) {n : ℕ} {y : Fin n → ℝ → Fin 3 → ℝ} (hy : IsArcSystem lam₂ (fun _ => f₂) y)
    (κ : Fin n → Bool) (h0 : ∀ i, y i 0 (l + 2) = 0)
    (h1 : ∀ i, y i 1 ((if κ i then l + 1 else l + 2) + 2) = 0) {c : Fin n → ℝ} {r : ℝ}
    (hc : IsArcParam lam₂ (fun _ => f₂) y (fun i _ => c i) r) {ord : List (Fin n)}
    (hperm : ord.Perm (List.finRange n)) (hsorted : ord.Pairwise fun i i' => c i < c i')
    (t s : Fin n → ℤˣ) :
    (Tr T o₂ F₂ E₂ lam₂ h₂ (op (CoarseStatedSkein.mk o₂ R _
      (arcSystemTangle hc fun i b => if b then s i else t i))) : ChekhovFock R w lam₂.side) =
      fanValue (R := R) w lam₂.side f₂ l κ ord t s := by
  have hlen : ord.length = n := by simpa using hperm.length_eq
  have hnodup : ord.Nodup := hperm.nodup_iff.2 (List.nodup_finRange n)
  -- the arcs listed by increasing height
  have hinj' : Function.Injective fun i : Fin n => ord.get (i.cast hlen.symm) := fun i j h =>
    Fin.cast_injective _ (hnodup.injective_get h)
  let e : Fin n ≃ Fin n := Equiv.ofBijective _ ⟨hinj', Finite.injective_iff_surjective.1 hinj'⟩
  have he : ∀ i, e i = ord.get (i.cast hlen.symm) := fun _ => rfl
  have hord : ord = (List.finRange n).map e := by
    refine List.ext_get (by simp [hlen]) fun i hi hi' => ?_
    simp [he]
  have hmono : StrictMono fun i => c (e i) := fun i j hij =>
    List.pairwise_iff_get.1 hsorted _ _ (by simpa using hij)
  have key := apply_mk_arcSystemTangle_fan_finRange hTr h₂ f₂ hinj l (hy.comp_equiv e)
    (fun i => κ (e i)) (fun i => h0 (e i)) (fun i => h1 (e i)) (hc.comp_equiv e) hmono
    (fun i => t (e i)) fun i => s (e i)
  rw [arcSystemTangle_comp_equiv hc e fun i b => if b then s i else t i] at key
  rw [key, hord]
  simp [fanValue, List.map_map, Function.comp_def]

end IsQuantumTrace

end Skein
