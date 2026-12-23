/-
Every loop is the loop of a push.
-/
import Canon.Lemmas.StableMappingClass.Closing.Push.HandleOrbit
import Canon.Lemmas.StableMappingClass.Closing.Push.Seed

/-!
# Existence of pushes

The loop of a push can be any element of `holedGroup g p`.  For two holes the push along `a 0`
moved by the automorphisms of the handles gives all loops; maps of holes give the loops in the
handles for any number of holes; the loop around the holes `j, …, p` is the loop of the twist
about the holes `j, …, p + 1` divided by the twist about the holes `j, …, p`.

## Main results

* `StableMappingClass.Closing.pushLoop_surjective`: every loop is pushed along.
-/

noncomputable section

namespace StableMappingClass.Closing

open Surface Surface.Johnson

variable {g p q : ℕ}

/-- An automorphism of the handles that fixes the word acts on the surface with one hole. -/
theorem exists_framedAut_of_wordStabilizer {β : MulAut (FreeGroup (Fin g ⊕ Fin g))}
    (hβ : β ∈ wordStabilizer g) :
    ∃ h : framedAut g 0, h.1.left 0 = 1 ∧
      ∀ x, h.1.right (handleHom g 0 x) = handleHom g 0 (β x) := by
  let e : holedGroup g 0 ≃* FreeGroup (Fin g ⊕ Fin g) :=
    FreeGroup.freeGroupCongr (Equiv.sumEmpty (Fin g ⊕ Fin g) (Fin 0))
  have he : ∀ x, e (handleHom g 0 x) = x := fun x => by
    refine congrArg (fun f : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g) => f x)
      (?_ : e.toMonoidHom.comp (handleHom g 0) = MonoidHom.id _)
    ext s
    simp [e, handleHom]
  let φ : MulAut (holedGroup g 0) := (e.trans β).trans e.symm
  have hφ : ∀ x, φ (handleHom g 0 x) = handleHom g 0 (β x) := fun x => by
    apply e.injective
    simp [φ, he]
  have hc : circle g 0 0 = handleHom g 0 (surfaceRelator g)⁻¹ := by
    rw [map_inv, eq_inv_iff_mul_eq_one]
    have := handleProd_mul_prod_circle (g := g) (p := 0)
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at this
    exact mul_eq_one_comm.1 this
  have hR : β (surfaceRelator g) = surfaceRelator g := MulAction.mem_stabilizer_iff.1 hβ
  exact ⟨⟨⟨1, φ⟩, fun j => by
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    simp only [Pi.one_apply, inv_one, one_mul, mul_one, hc, hφ, map_inv, hR]⟩, rfl, hφ⟩

/-- Adding a hole doubled from the only one. -/
theorem framedMap_fill_const (h : framedAut g 0) :
    framedMap g (fillMap 0) (framedMap g (doubleMap 0 0) h) = h := by
  rw [← MonoidHom.comp_apply, framedMap_comp,
    show (doubleMap 0 0).comp (fillMap 0) = OrderHom.id from
      OrderHom.ext _ _ (funext fun x => Subsingleton.elim (α := Fin 1) _ _), framedMap_id]
  rfl

/-- With two holes every loop is pushed along. -/
theorem pushLoop_surjective_zero {m : ℕ} : Function.Surjective (pushLoop (m + 1) 0) := by
  obtain ⟨s, hs⟩ := exists_pushLoop_eq_first (m := m)
  rw [← MonoidHom.range_eq_top]
  refine top_le_iff.1 ?_
  have key : (⊤ : Subgroup (FreeGroup (Fin (m + 1) ⊕ Fin (m + 1)))).map (handleHom (m + 1) 0) ≤
      (pushLoop (m + 1) 0).range := by
    rw [← closure_wordStabilizer_genA_eq_top, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨x, ⟨β, hβ, rfl⟩, rfl⟩
    obtain ⟨h, hw, hφ⟩ := exists_framedAut_of_wordStabilizer hβ
    refine ⟨⟨framedMap (m + 1) (doubleMap 0 0) h * s.1 * (framedMap (m + 1) (doubleMap 0 0) h)⁻¹,
      (MonoidHom.normal_ker _).conj_mem _ s.2 _⟩, ?_⟩
    rw [pushLoop_conj, framedMap_fill_const, hs, framedMap_left,
      show doubleMap 0 0 (Fin.last (0 + 1)) = 0 from rfl, hw]
    simpa [handleHom] using hφ (genA 0)
  refine le_trans ?_ key
  rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨x | j, rfl⟩
  · exact ⟨FreeGroup.of x, trivial, by simp [handleHom]⟩
  · exact j.elim0

/-- Cutting off at `j`: the holes from `j` on become one. -/
def cutMap (n j : ℕ) : Fin (n + 1) →o Fin (j + 1) :=
  ⟨fun x => ⟨min x j, by omega⟩, fun a b hab => by
    simp only [Fin.le_def] at *; omega⟩

/-- The values of a cut. -/
@[simp]
theorem cutMap_val (n j : ℕ) (x : Fin (n + 1)) : (cutMap n j x : ℕ) = min (x : ℕ) j := rfl

/-- The product of the loops from `j` on is pushed along. -/
theorem fibreProd_cutMap_mem {j : ℕ} (hj : j ≤ p) :
    fibreProd (cutMap p j) (circle g p) (Fin.last j) ∈ (pushLoop g p).range := by
  have hη : (cutMap (p + 1) j).comp (fillMap p) = cutMap p j :=
    OrderHom.ext _ _ (funext fun x => Fin.ext (by simp))
  set T₁ := framedMap g (cutMap (p + 1) j) (holeTwist g j (Fin.last j)) with hT₁
  set T₂ := framedMap g (addLastMap (cutMap p j)) (holeTwist g (j + 1) (Fin.last j).castSucc)
    with hT₂
  have h₁ : framedMap g (fillMap p) T₁ = framedMap g (cutMap p j) (holeTwist g j (Fin.last j)) := by
    rw [hT₁, ← MonoidHom.comp_apply, framedMap_comp, hη]
  have h₂ : framedMap g (fillMap p) T₂ = framedMap g (cutMap p j) (holeTwist g j (Fin.last j)) := by
    rw [hT₂, ← MonoidHom.comp_apply, framedMap_comp, addLastMap_comp_fillMap, ← framedMap_comp,
      MonoidHom.comp_apply, framedMap_fill_holeTwist]
  have hmem : T₂⁻¹ * T₁ ∈ fillKernel g p := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h₁, h₂, inv_mul_cancel]
  refine ⟨⟨_, hmem⟩, ?_⟩
  have e₂ : T₂.1.left (Fin.last (p + 1)) = 1 := by
    rw [hT₂, framedMap_left, addLastMap_last, holeTwist_left,
      Pi.mulSingle_eq_of_ne (Fin.castSucc_lt_last _).ne', map_one]
  have e₂' : (T₂⁻¹).1.left (Fin.last (p + 1)) = 1 := by
    have := congrArg (fun t : framedAut g (p + 1) => t.1.left (Fin.last (p + 1)))
      (mul_inv_cancel T₂)
    simp only [Subgroup.coe_mul, SemidirectProduct.mul_left, Pi.mul_apply, e₂, one_mul] at this
    exact (MulEquiv.map_eq_one_iff T₂.1.right).1 this
  have hlast : cutMap (p + 1) j (Fin.last (p + 1)) = Fin.last j :=
    Fin.ext (by simp; omega)
  rw [pushLoop_apply, Subgroup.coe_mul, SemidirectProduct.mul_left,
    Pi.mul_apply, tupleAut_apply, e₂', one_mul, hT₁, framedMap_left, hlast, holeTwist_left,
    Pi.mulSingle_eq_same]
  change holedMap g (fillMap p) ((T₂⁻¹).1.right _) = _
  rw [← transportEnd_holedMap, ← framedMap_right, map_inv, h₂]
  rw [holedMap_holedMap, hη, ← map_inv, framedMap_right, transportEnd_holedMap]
  exact holedMap_circle _ _

/-- The fibre of a cut, one step on. -/
theorem fibreProd_cutMap_succ {j : ℕ} (hj : j < p) :
    fibreProd (cutMap p j) (circle g p) (Fin.last j) =
      circle g p ⟨j, by omega⟩ * fibreProd (cutMap p (j + 1)) (circle g p) (Fin.last (j + 1)) := by
  have h : fibre (cutMap p j) (Fin.last j) =
      (⟨j, by omega⟩ : Fin (p + 1)) :: fibre (cutMap p (j + 1)) (Fin.last (j + 1)) := by
    refine (pairwise_fibre _ _).eq_of_mem_iff
      (List.pairwise_cons.2 ⟨fun x hx => ?_, pairwise_fibre _ _⟩) fun x => ?_
    · simp [Fin.ext_iff] at hx
      simp only [Fin.lt_def]
      omega
    · simp [Fin.ext_iff]
      omega
  simp [fibreProd, h]

/-- **Every loop is the loop of a push.** -/
theorem pushLoop_surjective (hg : 0 < g) : Function.Surjective (pushLoop g p) := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  rw [← MonoidHom.range_eq_top]
  refine top_le_iff.1 ?_
  rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨x | j, rfl⟩
  · obtain ⟨s, hs⟩ := pushLoop_surjective_zero (m := m) (FreeGroup.of (Sum.inl x))
    refine ⟨⟨_, framedMap_addLast_mem (θ := cutMap p 0) s.2⟩, ?_⟩
    rw [pushLoop_addLast, hs, holedMap_handle]
  · rw [← circle_castSucc]
    have h := fibreProd_cutMap_succ (g := m + 1) (p := p) (j := j) j.isLt
    have h1 := fibreProd_cutMap_mem (g := m + 1) (p := p) (j := j) j.isLt.le
    have h2 := fibreProd_cutMap_mem (g := m + 1) (p := p) (j := j + 1) j.isLt
    rw [h] at h1
    simp only [SetLike.mem_coe]
    have := mul_mem h1 (inv_mem h2)
    rwa [mul_inv_cancel_right] at this

end StableMappingClass.Closing
