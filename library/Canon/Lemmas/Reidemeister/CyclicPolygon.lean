/-
Closed polygons with cyclically numbered vertices inscribed in a family of closed curves.
-/
import Canon.Lemmas.Reidemeister.Polygon
import Canon.Lemmas.Reidemeister.RobustEmbedding

/-!
# Polygons inscribed in a family of closed curves

The polygonal configurations of `Canon.Lemmas.Reidemeister.Polygon` are specialised to families of
closed polygons with `m` vertices each, the vertices of the polygon `i` being numbered by the
residues modulo `m`.

* `Reidemeister.cyclicNext`: the successor `(i, k) ↦ (i, k + 1)` of a vertex.
* `Reidemeister.inscribed`: the polygons inscribed in closed curves of period `2π`, with vertices
  at the parameters `a + k * (2π / m)`.

For a curve family (`Reidemeister.IsCurveFamily`, the data of an isotopy of links) the main results
are, for all large enough `m`:

* `Reidemeister.IsCurveFamily.exists_isEmbedded_of_close`: every polygon whose vertices are close
  to those of an inscribed polygon, on the scale of the mesh `2π / m`, is embedded;
* `Reidemeister.IsCurveFamily.exists_slideChain_inscribed`: the polygons inscribed in the curves at
  the two ends of the time interval are joined by a chain of slides.
-/

open Set

namespace Reidemeister

variable {ι : Type*} {E : Type*}

/-- The successor of a vertex on a family of closed polygons with `m` vertices each: the vertices
of the polygon `i` are indexed by the residues modulo `m`, and the edges run from the vertex
`(i, k)` to the vertex `(i, k + 1)`. -/
def cyclicNext (ι : Type*) (m : ℕ) (p : ι × ZMod m) : ι × ZMod m := (p.1, p.2 + 1)

/-- The successor map on cyclically indexed vertices is injective. -/
theorem cyclicNext_injective (ι : Type*) (m : ℕ) : Function.Injective (cyclicNext ι m) := by
  intro p q h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (show (p.1, p.2 + 1) = (q.1, q.2 + 1) from h)
  exact Prod.ext h1 (add_right_cancel h2)

/-- The polygons inscribed in the closed curves `c i` of period `2π` with `m` vertices each: the
vertex `(i, k)` is the point of the curve `c i` at the parameter `a + k * (2π / m)`, where the
offset `a` is the parameter of the vertex `(i, 0)`. -/
noncomputable def inscribed (m : ℕ) (a : ℝ) (c : ι → ℝ → E) (p : ι × ZMod m) : E :=
  c p.1 (a + (p.2.val : ℝ) * (2 * Real.pi / m))

/-- The vertex of the inscribed polygon whose index is the residue of the integer `k` is the point
of the curve at the parameter `a + k * (2π / m)`. -/
theorem inscribed_intCast {m : ℕ} [NeZero m] {c : ι → ℝ → E}
    (hc : ∀ i, Function.Periodic (c i) (2 * Real.pi)) (a : ℝ) (i : ι) (k : ℤ) :
    inscribed m a c (i, (k : ZMod m)) = c i (a + k * (2 * Real.pi / m)) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have h2 : ((k : ZMod m).val : ℤ) = k % m := ZMod.val_intCast k
  have h3 : (k : ℝ) = ((k : ZMod m).val : ℝ) + ((k / (m : ℤ) : ℤ) : ℝ) * m := by
    have h4 : k = ((k : ZMod m).val : ℤ) + (k / (m : ℤ)) * m := by
      rw [h2, mul_comm]
      exact (Int.emod_add_mul_ediv k m).symm
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) h4
  have h6 : a + k * (2 * Real.pi / m) =
      a + ((k : ZMod m).val : ℝ) * (2 * Real.pi / m) + ((k / (m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    conv_lhs => rw [h3]
    field_simp
    ring
  rw [h6]
  exact ((hc i).int_mul _ _).symm

namespace IsCurveFamily

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G D : ι → ℝ → ℝ → E}

/-- The polygons inscribed in the curves of a curve family at the time `u`, with an offset that
moves linearly from `a` to `a'`, depend continuously on `u`. -/
theorem continuous_inscribed (hG : IsCurveFamily G D) (m : ℕ) (a a' : ℝ) :
    Continuous fun u : ℝ => inscribed m ((1 - u) * a + u * a') (fun i => G i u) := by
  refine continuous_pi fun p => ?_
  exact (hG.continuous p.1).comp (continuous_id.prodMk (by fun_prop))

/-- **Polygons near an inscribed polygon are embedded.**  For a curve family there are a number
`N` and a constant `κ > 0` such that for every `m ≥ N`, every time `u` in `[0, 1]` and every offset
`a`, every family of closed polygons with `m` vertices each whose vertices lie within
`κ * (2π / m)` of the vertices of the polygons inscribed in the curves at time `u` is embedded. -/
theorem exists_isEmbedded_of_close [Finite ι] (hG : IsCurveFamily G D) :
    ∃ N : ℕ, ∃ κ, 0 < κ ∧ ∀ m : ℕ, N ≤ m → ∀ u ∈ Icc (0 : ℝ) 1, ∀ (a : ℝ) (w : ι × ZMod m → E),
      (∀ p, ‖w p - inscribed m a (fun i => G i u) p‖ ≤ κ * (2 * Real.pi / m)) →
      IsEmbedded (cyclicNext ι m) w := by
  obtain ⟨h₀, hh₀, κ, hκ, H⟩ := hG.exists_robust_embedding
  refine ⟨max 1 ⌈2 * Real.pi / h₀⌉₊, κ, hκ, ?_⟩
  intro m hm u hu a w hw
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have : NeZero m := ⟨by omega⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set h : ℝ := 2 * Real.pi / m with hh
  have hpos : 0 < h := by positivity
  have hmh : (m : ℝ) * h = 2 * Real.pi := by
    rw [hh]
    field_simp
  have hle : h ≤ h₀ := by
    have h1 : 2 * Real.pi / h₀ ≤ m := by
      have h2 : (⌈2 * Real.pi / h₀⌉₊ : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
      exact (Nat.le_ceil _).trans h2
    rw [hh, div_le_iff₀ hmpos]
    rw [div_le_iff₀ hh₀] at h1
    linarith
  have key := H u hu h hpos hle (fun _ => (m : ℤ)) (fun _ k => a + k * h)
    (fun i k => w (i, (k : ZMod m)))
    (fun i k => by
      push_cast
      linarith)
    (fun i k => by
      push_cast
      linarith)
    (fun i k => by
      push_cast
      linarith)
    (fun i k => by simp)
    (fun i k => by
      have h1 := hw (i, (k : ZMod m))
      rwa [inscribed_intCast (fun i => hG.periodic i u)] at h1)
  intro p q s hs t ht hpq
  have hp : w (p.1, (((p.2.val : ℕ) : ℤ) : ZMod m)) = w p := by simp
  have hp' : w (p.1, ((((p.2.val : ℕ) : ℤ) + 1 : ℤ) : ZMod m)) = w (cyclicNext ι m p) := by
    simp [cyclicNext]
  have hq : w (q.1, (((q.2.val : ℕ) : ℤ) : ZMod m)) = w q := by simp
  have hq' : w (q.1, ((((q.2.val : ℕ) : ℤ) + 1 : ℤ) : ZMod m)) = w (cyclicNext ι m q) := by
    simp [cyclicNext]
  obtain ⟨h1, h2, z, hz⟩ := key p.1 q.1 (p.2.val : ℤ) (q.2.val : ℤ) s hs t ht (by
    simp only [hp, hp', hq, hq', AffineMap.lineMap_apply_module]
    exact hpq)
  refine ⟨Prod.ext h1 ?_, h2⟩
  have h3 : (((q.2.val : ℕ) : ℤ) : ZMod m) = ((((p.2.val : ℕ) : ℤ) + z * (m : ℤ) : ℤ) : ZMod m) :=
    congrArg (fun x : ℤ => (x : ZMod m)) hz
  simpa using h3.symm

/-- **An isotopy gives a chain of slides between inscribed polygons.**  For a curve family there
is a number `N` such that for every `m ≥ N` and all offsets `a`, `a'`, the polygons with `m`
vertices each inscribed in the curves at time `0` with offset `a` are joined by a chain of slides
to the polygons inscribed in the curves at time `1` with offset `a'`. -/
theorem exists_slideChain_inscribed [Finite ι] [DecidableEq ι] (hG : IsCurveFamily G D) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ a a' : ℝ,
      SlideChain (cyclicNext ι m) (inscribed m a (fun i => G i 0))
        (inscribed m a' (fun i => G i 1)) := by
  obtain ⟨N, κ, hκ, H⟩ := hG.exists_isEmbedded_of_close
  refine ⟨max 1 N, fun m hm a a' => ?_⟩
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hmN : N ≤ m := (le_max_right _ _).trans hm
  have : NeZero m := ⟨by omega⟩
  have h := slideChain_of_path (cyclicNext_injective ι m)
    (hG.continuous_inscribed m a a').continuousOn
    (fun u hu => H m hmN u hu _ _ fun p => by
      rw [sub_self, norm_zero]
      positivity)
  simpa using h

end IsCurveFamily

end Reidemeister
