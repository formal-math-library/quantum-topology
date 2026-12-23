import Canon.Lemmas.PointedMorita.CoverCollapse

/-!
# The collapses of a line

A collapse of the line is a monotone surjection of the extended line to itself, together with `k`
cut points of its target.  The collapses for which the preimages of the `k + 1` intervals between
the cut points lie in given intervals are ordered by factorisation.  The collapse that shrinks just
the gaps between the intervals of a disjoint system is the first one whose preimages lie in them.
So if the given intervals increase weakly, the collapses form an ordered set with a weakly
contractible nerve, like the disjoint systems.

## Main definitions

* `PointedMorita.LineCollapse`: the collapses of the line into given intervals.

## Main results

* `PointedMorita.exists_isDisjointSystem`: the preimages of the intervals between the cut points.
* `PointedMorita.LineCollapse.hasContractibleNerve`
-/

open CategoryTheory HigherCat Set FactorizationHomology

noncomputable section

namespace PointedMorita

/-- The dual of an ordered set with a weakly contractible nerve has one. -/
theorem HasContractibleNerve.dual {P : Type*} [Preorder P] (h : HasContractibleNerve P) :
    HasContractibleNerve Pᵒᵈ :=
  FoundationalLemmas.Cofinal.isWeakEquivalence_nerve_of_equivalence (orderDualEquivalence P)
    (FoundationalLemmas.Cofinal.isWeakEquivalence_nerve_op h)

/-- A monotone surjection of the extended line to itself has adjoints on both sides. -/
theorem exists_galoisConnection {f : EReal →o EReal} (hf : Function.Surjective f) :
    ∃ l r : EReal → EReal, GaloisConnection l f ∧ GaloisConnection f r := by
  have hc := f.monotone.continuous_of_surjective hf
  refine ⟨fun b => sInf {x | b ≤ f x}, fun b => sSup {x | f x ≤ b}, fun b x =>
    ⟨fun h => le_trans ?_ (f.monotone h), fun h => sInf_le h⟩,
    fun x b => ⟨fun h => le_sSup h, fun h => (f.monotone h).trans ?_⟩⟩
  · rw [Monotone.map_sInf_of_continuousAt hc.continuousAt f.monotone (Stratification.map_top hf)]
    exact le_sInf (by rintro _ ⟨x, hx, rfl⟩; exact hx)
  · rw [Monotone.map_sSup_of_continuousAt hc.continuousAt f.monotone (Stratification.map_bot hf)]
    exact sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hx)

variable {k : ℕ}

/-- The interval `j` between the points `c`. -/
def between (c : Fin k → ℝ) (j : Fin (k + 1)) : Set ℝ :=
  {x | ∀ i, (i.castSucc < j → c i < x) ∧ (j ≤ i.castSucc → x < c i)}

/-- The preimages of the intervals between given points under a monotone surjection of the extended
line are disjoint intervals in increasing order. -/
theorem exists_isDisjointSystem {c : Fin k → ℝ} (hc : StrictMono c) {f : EReal →o EReal}
    (hf : Function.Surjective f) : ∃ S : Fin (k + 1) → ERealᵒᵈ × EReal, IsDisjointSystem S ∧
      ∀ x j, x ∈ Ioo (S j).1.ofDual (S j).2 ↔ ∃ y ∈ between c j, f x = (y : ℝ) := by
  obtain ⟨l, r, hl, hr⟩ := exists_galoisConnection hf
  let lo (j : Fin (k + 1)) : EReal :=
    (Finset.univ.filter fun i : Fin k => i.castSucc < j).sup fun i => (c i : EReal)
  let hi (j : Fin (k + 1)) : EReal :=
    (Finset.univ.filter fun i : Fin k => j ≤ i.castSucc).inf fun i => (c i : EReal)
  have hlo (j) {y : EReal} (hy : ⊥ < y) : lo j < y ↔ ∀ i : Fin k, i.castSucc < j → c i < y := by
    simp [lo, Finset.sup_lt_iff hy]
  have hhi (j) {y : EReal} (hy : y < ⊤) : y < hi j ↔ ∀ i : Fin k, j ≤ i.castSucc → y < c i := by
    simp [hi, Finset.lt_inf_iff hy]
  have hlt (j) : lo j < hi j := by
    rw [hlo j ((hhi j bot_lt_top).2 fun i _ => EReal.bot_lt_coe _)]
    exact fun i hij => (hhi j (EReal.coe_lt_top _)).2 fun i' hi' =>
      EReal.coe_lt_coe_iff.2 (hc (Fin.castSucc_lt_castSucc_iff.1 (hij.trans_le hi')))
  have hle (j j') (h : j < j') : hi j ≤ lo j' := by
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (h.trans_le (Fin.le_last _)).ne
    exact (Finset.inf_le ((Finset.mem_filter_univ _).2 le_rfl)).trans
      (Finset.le_sup (f := fun i => (c i : EReal)) ((Finset.mem_filter_univ _).2 h))
  refine ⟨fun j => (OrderDual.toDual (r (lo j)), l (hi j)),
    ⟨fun j => ?_, fun j j' h => ?_⟩, fun x j => ?_⟩
  · exact lt_of_not_ge fun h => (hlt j).not_ge (((hl _ _).1 h).trans ((hr _ _).2 le_rfl))
  · obtain ⟨x, hx⟩ := hf (hi j)
    exact ((hl _ _).2 hx.ge).trans ((hr _ _).1 (hx.trans_le (hle j j' h)))
  · have : x ∈ Ioo (r (lo j)) (l (hi j)) ↔ f x ∈ Ioo (lo j) (hi j) := by
      rw [mem_Ioo, mem_Ioo, ← not_le, ← not_le, ← hr x, hl _ x, not_le, not_le]
    refine this.trans ⟨fun h => ?_, ?_⟩
    · have e := EReal.coe_toReal (h.2.trans_le le_top).ne (bot_le.trans_lt h.1).ne'
      refine ⟨_, fun i => ⟨fun hi => ?_, fun hi => ?_⟩, e.symm⟩
      · rw [← EReal.coe_lt_coe_iff, e]
        exact (hlo j (bot_le.trans_lt h.1)).1 h.1 i hi
      · rw [← EReal.coe_lt_coe_iff, e]
        exact (hhi j (h.2.trans_le le_top)).1 h.2 i hi
    · rintro ⟨y, hy, h⟩
      rw [h]
      exact ⟨(hlo j (EReal.bot_lt_coe _)).2 fun i hi => EReal.coe_lt_coe_iff.2 ((hy i).1 hi),
        (hhi j (EReal.coe_lt_top _)).2 fun i hi => EReal.coe_lt_coe_iff.2 ((hy i).2 hi)⟩

/-- A *collapse* of the line into the intervals `R`: a monotone surjection of the extended line to
itself and cut points of its target such that the preimage of the interval `j` between the cut
points lies in `R j`. -/
structure LineCollapse (R : Fin (k + 1) → ERealᵒᵈ × EReal) where
  /-- The cut points. -/
  cut : Fin k → ℝ
  strictMono_cut : StrictMono cut
  /-- The monotone surjection. -/
  map : EReal →o EReal
  surjective_map : Function.Surjective map
  mem_Ioo : ∀ x (y : ℝ) j, map x = y → y ∈ between cut j → x ∈ Ioo (R j).1.ofDual (R j).2

namespace LineCollapse

variable {R : Fin (k + 1) → ERealᵒᵈ × EReal}

/-- The collapses of the line are ordered by factorisation. -/
instance : Preorder (LineCollapse R) where
  le f g := ∃ σ : EReal →o EReal, σ.comp f.map = g.map ∧
    ∀ (x y : ℝ) j, σ x = y → y ∈ between g.cut j → x ∈ between f.cut j
  le_refl f := ⟨OrderHom.id, rfl, fun x y j h hy => by
    obtain rfl : x = y := EReal.coe_injective h
    exact hy⟩
  le_trans f g h := by
    rintro ⟨σ, hσ, hσ'⟩ ⟨τ, hτ, hτ'⟩
    refine ⟨τ.comp σ, by rw [← hτ, ← hσ]; rfl, fun x z j hz hj => ?_⟩
    have hs : Function.Surjective τ := fun y => by
      obtain ⟨x, hx⟩ := h.surjective_map y
      exact ⟨g.map x, (congrArg (fun f : EReal →o EReal => f x) hτ).trans hx⟩
    obtain ⟨y, hy⟩ := Stratification.exists_real hs hz
    exact hσ' x y j hy (hτ' y z j (hy ▸ hz) hj)

/-- The collapses of the line into given intervals whose ends increase weakly form an ordered set
with a weakly contractible nerve. -/
theorem hasContractibleNerve (h₁ : Monotone fun j => (R j).1.ofDual)
    (h₂ : Monotone fun j => (R j).2) (hR : ∀ j, (R j).1.ofDual < (R j).2) :
    HasContractibleNerve (LineCollapse R) := by
  choose S hS hS' using fun f : LineCollapse R =>
    exists_isDisjointSystem f.strictMono_cut f.surjective_map
  let Q := {S : Fin (k + 1) → ERealᵒᵈ × EReal // IsDisjointSystem S ∧ S ≤ R}
  have hSR (f : LineCollapse R) : S f ≤ R := fun j =>
    (Ioo_subset_Ioo_iff ((hS f).1 j)).1 fun x hx => by
      obtain ⟨y, hy, h⟩ := (hS' f x j).1 hx
      exact f.mem_Ioo x y j h hy
  let c (T : Qᵒᵈ) : LineCollapse R :=
    { cut := PointedMorita.cut T.ofDual.2.1
      strictMono_cut := PointedMorita.strictMono_cut _
      map := collapse T.ofDual.2.1
      surjective_map := surjective_collapse _
      mem_Ioo := fun x y j h hy => by
        have := (mem_Ioo_iff_cut _ h j).2 hy
        exact ⟨lt_of_le_of_lt (T.ofDual.2.2 j).1 this.1, this.2.trans_le (T.ofDual.2.2 j).2⟩ }
  refine .of_galoisConnection (l := c) (r := fun f => OrderDual.toDual ⟨S f, hS f, hSR f⟩)
    (fun T f => ⟨?_, fun h => ?_⟩) (hasContractibleNerve_disjointSystems h₁ h₂ hR).dual
  · rintro ⟨σ, hσ, h⟩ j
    refine (Ioo_subset_Ioo_iff ((hS f).1 j)).1 fun x hx => ?_
    obtain ⟨y, hy, e⟩ := (hS' f x j).1 hx
    have e : σ (collapse T.ofDual.2.1 x) = y :=
      (congrArg (fun f : EReal →o EReal => f x) hσ).trans e
    obtain ⟨z, hz⟩ := Stratification.exists_real (fun y => by
      obtain ⟨x, hx⟩ := f.surjective_map y
      exact ⟨_, (congrArg (fun f : EReal →o EReal => f x) hσ).trans hx⟩) e
    exact (mem_Ioo_iff_cut _ hz j).2 (h z y j (hz ▸ e) hy)
  · have h' (j) : S f j ≤ T.ofDual.1 j := h j
    obtain ⟨σ, hσ⟩ := exists_comp_eq (surjective_collapse T.ofDual.2.1) (ρ' := f.map)
      fun x x' hx e => by
        refine (f.map.monotone hx).antisymm (not_lt.1 fun hlt => ?_)
        obtain ⟨a, ha, ha'⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
        obtain ⟨b, hb, hb'⟩ := EReal.lt_iff_exists_real_btwn.1 ha'
        obtain ⟨y, hy, hy'⟩ := (Ioo_infinite (EReal.coe_lt_coe_iff.1 hb)).exists_notMem_finite
          (finite_range f.cut)
        obtain ⟨j, hj⟩ := Stratification.exists_mem_region (n := 1) (m := 0)
          ⟨fun _ => SimplexCategory.mk k, fun _ => f.cut, fun _ => f.strictMono_cut⟩ 0 hy'
        obtain ⟨z, hz⟩ := f.surjective_map y
        have hz' := (hS' f z j).2 ⟨y, hj, hz⟩
        refine ((collapse_eq_iff _ hx).1 e j).not_gt (lt_trans (b := z) (max_lt ?_ ?_)
          (lt_min ?_ ?_))
        · exact f.map.monotone.reflect_lt (ha.trans (hz ▸ EReal.coe_lt_coe_iff.2 hy.1))
        · exact lt_of_le_of_lt (h' j).1 hz'.1
        · exact f.map.monotone.reflect_lt
            ((hz ▸ EReal.coe_lt_coe_iff.2 hy.2 : f.map z < b).trans hb')
        · exact hz'.2.trans_le (h' j).2
    refine ⟨σ, hσ, fun x y j e hy => ?_⟩
    obtain ⟨z, hz⟩ := surjective_collapse T.ofDual.2.1 x
    have hz' := (hS' f z j).2 ⟨y, hy, by rw [← hσ, ← e, ← hz]; rfl⟩
    exact (mem_Ioo_iff_cut _ hz j).1 ⟨lt_of_le_of_lt (h' j).1 hz'.1, hz'.2.trans_le (h' j).2⟩

end LineCollapse

end PointedMorita
