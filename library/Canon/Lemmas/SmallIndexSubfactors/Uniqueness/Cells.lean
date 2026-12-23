import Canon.SmallIndexSubfactors.BiunitaryConnection

/-!
# Gauges of biunitary cells on a square of four graphs

A gauge puts a phase on every edge and multiplies a cell by the phases of its four edges. The
square, biunitarity and gauge equivalence are defined in
`Canon.SmallIndexSubfactors.BiunitaryConnection`.

## Main results

* `SmallIndexSubfactors.Square.IsBiunitary.act`: biunitarity is invariant under gauge.
* `SmallIndexSubfactors.exists_act_eq_norm`: along a triangular list of cells, each with an edge
  of its own, a gauge makes all values positive.
-/

open scoped ComplexConjugate

namespace SmallIndexSubfactors

variable {X Y Z U : Type}

/-- The four edges of a cell. -/
def cellEdges [DecidableEq (Edge X Y Z U)] (k : X × U × Z × Y) : Finset (Edge X Y Z U) :=
  {.inl (.inl (k.1, k.2.2.2)), .inl (.inr (k.2.2.1, k.2.1)), .inr (.inl (k.1, k.2.2.1)),
    .inr (.inr (k.2.2.2, k.2.1))}

/-- The trivial gauge. -/
theorem GaugeEq.refl (W : Cells X Y Z U) : GaugeEq W W :=
  ⟨1, by funext x u z y; simp [act, phase]⟩

/-- Gauges compose. -/
theorem act_mul (g h : Edge X Y Z U → Circle) (W : Cells X Y Z U) :
    act (g * h) W = act g (act h W) := by
  funext x u z y
  simp only [act, phase, Pi.mul_apply, Circle.coe_mul]
  ring

/-- A gauge can be undone. -/
theorem GaugeEq.symm {W W' : Cells X Y Z U} (h : GaugeEq W W') : GaugeEq W' W := by
  obtain ⟨g, rfl⟩ := h
  refine ⟨g⁻¹, ?_⟩
  rw [← act_mul, inv_mul_cancel]
  funext x u z y
  simp [act, phase]

/-- Differing by a gauge is transitive. -/
theorem GaugeEq.trans {W W' W'' : Cells X Y Z U} (h : GaugeEq W W') (h' : GaugeEq W' W'') :
    GaugeEq W W'' := by
  obtain ⟨g, rfl⟩ := h
  obtain ⟨g', rfl⟩ := h'
  exact ⟨g' * g, act_mul g' g W⟩

namespace Square

/-- Biunitarity is invariant under gauge. -/
theorem IsBiunitary.act [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [DecidableEq X]
    [DecidableEq Y] [DecidableEq Z] [DecidableEq U] {G : Square X Y Z U} {W : Cells X Y Z U}
    (hW : G.IsBiunitary W) (g : Edge X Y Z U → Circle) :
    G.IsBiunitary (SmallIndexSubfactors.act g W) := by
  have h1 : ∀ e, (g e : ℂ) * conj (g e : ℂ) = 1 := fun e => by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  refine ⟨fun x u z y h => by simp [SmallIndexSubfactors.act, hW.eq_zero x u z y h],
    fun x u z z' h₁ h₂ h₃ h₄ => ?_, fun x u y y' h₁ h₂ h₃ h₄ => ?_,
    fun z y x x' h₁ h₂ h₃ h₄ => ?_, fun z y u u' h₁ h₂ h₃ h₄ => ?_⟩
  all_goals simp only [SmallIndexSubfactors.act, phase, Circle.coe_mul, map_mul]
  · calc _ = ((g (.inl (.inr (z, u))) : ℂ) * conj (g (.inl (.inr (z', u))) : ℂ) *
          ((g (.inr (.inl (x, z))) : ℂ) * conj (g (.inr (.inl (x, z'))) : ℂ))) *
          ∑ y, W x u z y * conj (W x u z' y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          linear_combination ((g (.inl (.inr (z, u))) : ℂ) *
            conj (g (.inl (.inr (z', u))) : ℂ) *
            (g (.inr (.inl (x, z))) : ℂ) * conj (g (.inr (.inl (x, z'))) : ℂ) * W x u z y *
            conj (W x u z' y)) * (h1 (.inl (.inl (x, y))) *
              (g (.inr (.inr (y, u))) : ℂ) * conj (g (.inr (.inr (y, u))) : ℂ) +
              h1 (.inr (.inr (y, u))))
      _ = _ := by
          rw [hW.sum_Y x u z z' h₁ h₂ h₃ h₄]
          split_ifs with h
          · subst h; simp [h1]
          · simp
  · calc _ = ((g (.inl (.inl (x, y))) : ℂ) * conj (g (.inl (.inl (x, y'))) : ℂ) *
          ((g (.inr (.inr (y, u))) : ℂ) * conj (g (.inr (.inr (y', u))) : ℂ))) *
          ∑ z, W x u z y * conj (W x u z y') := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          linear_combination ((g (.inl (.inl (x, y))) : ℂ) *
            conj (g (.inl (.inl (x, y'))) : ℂ) *
            (g (.inr (.inr (y, u))) : ℂ) * conj (g (.inr (.inr (y', u))) : ℂ) * W x u z y *
            conj (W x u z y')) * (h1 (.inl (.inr (z, u))) *
              (g (.inr (.inl (x, z))) : ℂ) * conj (g (.inr (.inl (x, z))) : ℂ) +
              h1 (.inr (.inl (x, z))))
      _ = _ := by
          rw [hW.sum_Z x u y y' h₁ h₂ h₃ h₄]
          split_ifs with h
          · subst h; simp [h1]
          · simp
  · calc _ = ((g (.inl (.inl (x, y))) : ℂ) * conj (g (.inl (.inl (x', y))) : ℂ) *
          ((g (.inr (.inl (x, z))) : ℂ) * conj (g (.inr (.inl (x', z))) : ℂ))) *
          ∑ u, (G.wU u : ℂ) * (W x u z y * conj (W x' u z y)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          linear_combination ((g (.inl (.inl (x, y))) : ℂ) *
            conj (g (.inl (.inl (x', y))) : ℂ) *
            (g (.inr (.inl (x, z))) : ℂ) * conj (g (.inr (.inl (x', z))) : ℂ) * W x u z y *
            conj (W x' u z y) * (G.wU u : ℂ)) * (h1 (.inl (.inr (z, u))) *
              (g (.inr (.inr (y, u))) : ℂ) * conj (g (.inr (.inr (y, u))) : ℂ) +
              h1 (.inr (.inr (y, u))))
      _ = _ := by
          rw [hW.sum_U z y x x' h₁ h₂ h₃ h₄]
          split_ifs with h
          · subst h; simp [h1]
          · simp
  · calc _ = ((g (.inl (.inr (z, u))) : ℂ) * conj (g (.inl (.inr (z, u'))) : ℂ) *
          ((g (.inr (.inr (y, u))) : ℂ) * conj (g (.inr (.inr (y, u'))) : ℂ))) *
          ∑ x, (G.wX x : ℂ) * (W x u z y * conj (W x u' z y)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          linear_combination ((g (.inl (.inr (z, u))) : ℂ) *
            conj (g (.inl (.inr (z, u'))) : ℂ) *
            (g (.inr (.inr (y, u))) : ℂ) * conj (g (.inr (.inr (y, u'))) : ℂ) * W x u z y *
            conj (W x u' z y) * (G.wX x : ℂ)) * (h1 (.inl (.inl (x, y))) *
              (g (.inr (.inl (x, z))) : ℂ) * conj (g (.inr (.inl (x, z))) : ℂ) +
              h1 (.inr (.inl (x, z))))
      _ = _ := by
          rw [hW.sum_X z y u u' h₁ h₂ h₃ h₄]
          split_ifs with h
          · subst h; simp [h1]
          · simp

end Square

/-- The phase of a cell as a product over its edges. -/
theorem phase_eq_prod [DecidableEq (Edge X Y Z U)] (g : Edge X Y Z U → Circle) (x : X) (u : U)
    (z : Z) (y : Y) : phase g x u z y = ∏ e ∈ cellEdges (x, u, z, y), g e := by
  simp [phase, cellEdges, mul_assoc]

/-- Along a list of cells, each with an edge of its own that is on none of the later cells, some
gauge makes the values non-negative reals. -/
theorem exists_act_eq_norm [DecidableEq (Edge X Y Z U)] (W : Cells X Y Z U)
    (l : List ((X × U × Z × Y) × Edge X Y Z U)) (hmem : ∀ p ∈ l, p.2 ∈ cellEdges p.1)
    (hl : l.Pairwise fun p q => p.2 ∉ cellEdges q.1) :
    ∃ g : Edge X Y Z U → Circle, ∀ p ∈ l, act g W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 =
      (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ) := by
  induction l with
  | nil => exact ⟨1, by simp⟩
  | cons p l ih =>
    obtain ⟨g, hg⟩ := ih (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
      (List.pairwise_cons.1 hl).2
    obtain ⟨⟨x, u, z, y⟩, e⟩ := p
    set w := W x u z y with hw
    refine ⟨Function.update g e
      (Circle.exp (-w.arg) / ∏ e' ∈ cellEdges (x, u, z, y) \ {e}, g e'), fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · have he : e ∈ cellEdges (x, u, z, y) := hmem _ List.mem_cons_self
      simp only [act, phase_eq_prod, Finset.prod_update_of_mem he, div_mul_cancel, ← hw]
      rw [Circle.coe_exp]
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
      rw [mul_left_comm, ← Complex.exp_add]
      simp
    · rw [← hg q hq]
      obtain ⟨⟨x', u', z', y'⟩, e'⟩ := q
      have he : e ∉ cellEdges (x', u', z', y') := (List.pairwise_cons.1 hl).1 _ hq
      simp only [act, phase_eq_prod, Finset.prod_update_of_notMem he]

end SmallIndexSubfactors
