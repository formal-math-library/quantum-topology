/-
Comparison of chain maps of the bar resolution, and normalised cocycles.
-/
import Canon.Lemmas.StableMappingClass.Kappa.ListBar
import Canon.Lemmas.StableMappingClass.GroupHomology.TransferCohomology

/-!
# Comparison and normalisation on the bar resolution of lists

An equivariant chain map of the bar resolution with augmentation zero is null-homotopic, so it
pulls cocycles back to coboundaries.  Applied to the projection onto the normalised chains this
gives every class a cocycle that vanishes on tuples with an entry one.

## Main results

* `StableMappingClass.ListBar.π_eq_of_chainMap`: cocycles differing by the pull-back along a chain
  map of augmentation zero have one class.
* `StableMappingClass.ListBar.exists_normalised`: every class has a normalised cocycle.
-/

open Finsupp groupCohomology CategoryTheory

universe u

noncomputable section

namespace StableMappingClass.ListBar

variable {k G : Type u} [CommRing k] [Group G]

/-- The boundary after an equivariant map. -/
theorem boundary_extendEquivariant (v : List G → Chain k G) (c : Chain k G) :
    boundary (extendEquivariant v c) = extendEquivariant (fun w => boundary (v w)) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp [hc, hd]
  | single b r => obtain ⟨γ, w⟩ := b; simp [boundary_translate]

/-- The augmentation after an equivariant map. -/
theorem aug_extendEquivariant (v : List G → Chain k G) (c : Chain k G) :
    aug (extendEquivariant v c) = linearCombination k (fun b : G × List G => aug (v b.2)) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp [hc, hd]
  | single b r => obtain ⟨γ, w⟩ := b; simp

/-- Composition of equivariant maps. -/
theorem extendEquivariant_comp (v u : List G → Chain k G) (c : Chain k G) :
    extendEquivariant v (extendEquivariant u c) =
      extendEquivariant (fun w => extendEquivariant v (u w)) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp [hc, hd]
  | single b r => obtain ⟨γ, w⟩ := b; simp [extendEquivariant_translate]

/-- An equivariant map on the boundary of a list depends on the values one length below only. -/
theorem extendEquivariant_faces_congr {v u : List G → Chain k G} {w : List G}
    (h : ∀ x : List G, x.length + 1 = w.length → v x = u x) :
    extendEquivariant v (faces w) = extendEquivariant u (faces w) :=
  linearCombination_faces_congr fun γ x hx => congrArg (translate γ) (h x hx)

/-- A cocycle vanishes on boundaries. -/
theorem evalList_boundary_eq_zero {n : ℕ} {f : (Fin n → G) → k}
    (hf : inhomogeneousCochains.d (Rep.trivial k G k) n f = 0) (c : Chain k G) :
    evalList (listCochain f) (boundary c) = 0 := by
  have hz : (fun w : List G => evalList (listCochain f) (faces w)) = fun _ => (0 : k) := by
    funext w
    rw [evalList_faces_listCochain, hf, listCochain]
    split <;> rfl
  rw [boundary, evalList_extendEquivariant, hz]
  change linearCombination k (0 : G × List G → k) c = 0
  simp

/-- The pull-back of a cocycle along a chain map is a cocycle. -/
theorem d_evalList_chainMap {T : List G → Chain k G}
    (hT : ∀ w, boundary (T w) = extendEquivariant T (faces w)) {n : ℕ} {f : (Fin n → G) → k}
    (hf : inhomogeneousCochains.d (Rep.trivial k G k) n f = 0) :
    inhomogeneousCochains.d (Rep.trivial k G k) n
      (fun x => evalList (listCochain f) (T (List.ofFn x))) = 0 := by
  funext x
  rw [← evalList_faces_ofFn (fun w => evalList (listCochain f) (T w)) x,
    ← evalList_extendEquivariant, ← hT]
  exact evalList_boundary_eq_zero hf _

/-- The approximations of a homotopy from a chain map to zero. -/
def homotopyApprox (D : List G → Chain k G) : ℕ → List G → Chain k G
  | 0, _ => 0
  | n + 1, w => cone (D w - extendEquivariant (homotopyApprox D n) (faces w))

/-- The approximations are stable above the length of the list. -/
theorem homotopyApprox_eq (D : List G → Chain k G) :
    ∀ (n : ℕ) (w : List G), w.length < n →
      homotopyApprox D n w = homotopyApprox D (w.length + 1) w
  | 0, w, h => absurd h (Nat.not_lt_zero _)
  | n + 1, w, h => by
    simp only [homotopyApprox]
    refine congrArg (fun c => cone (D w - c)) (extendEquivariant_faces_congr fun x hx => ?_)
    rw [homotopyApprox_eq D n x (by omega), ← hx]

/-- A homotopy from a chain map to zero. -/
def homotopy (D : List G → Chain k G) (w : List G) : Chain k G :=
  homotopyApprox D (w.length + 1) w

/-- The recursion of the homotopy. -/
theorem homotopy_eq (D : List G → Chain k G) (w : List G) :
    homotopy D w = cone (D w - extendEquivariant (homotopy D) (faces w)) :=
  congrArg (fun c => cone (D w - c)) (extendEquivariant_faces_congr fun x hx => by
    rw [homotopy, homotopyApprox_eq D w.length x (by omega)])

/-- **Comparison**: a chain map of augmentation zero is null-homotopic. -/
theorem boundary_homotopy {D : List G → Chain k G}
    (hD : ∀ w, boundary (D w) = extendEquivariant D (faces w)) (ha : ∀ w, aug (D w) = 0) :
    ∀ w, boundary (homotopy D w) + extendEquivariant (homotopy D) (faces w) = D w := by
  suffices h : ∀ (n : ℕ) (w : List G), w.length = n →
      boundary (homotopy D w) + extendEquivariant (homotopy D) (faces w) = D w from
    fun w => h _ w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    have haH : ∀ x, aug (homotopy D x) = 0 := fun x => by rw [homotopy_eq, aug_cone]
    have hd : boundary (D w - extendEquivariant (homotopy D) (faces w)) = 0 := by
      have he : extendEquivariant (fun x => boundary (homotopy D x)) (faces w) =
          extendEquivariant (fun x => D x - extendEquivariant (homotopy D) (faces x)) (faces w) :=
        extendEquivariant_faces_congr fun x hx =>
          eq_sub_of_add_eq (ih x.length (by omega) x rfl)
      have hsub : extendEquivariant (fun x => D x - extendEquivariant (homotopy D) (faces x))
          (faces w) = extendEquivariant D (faces w) -
            extendEquivariant (homotopy D) (boundary (faces w)) := by
        rw [boundary, extendEquivariant_comp]
        simp only [extendEquivariant, linearCombination_apply, ← Finsupp.sum_sub, map_sub,
          smul_sub]
      rw [map_sub, hD, boundary_extendEquivariant, he, hsub, boundary_faces, map_zero, sub_zero,
        sub_self]
    have haug : aug (D w - extendEquivariant (homotopy D) (faces w)) = 0 := by
      simp [ha, aug_extendEquivariant, haH, linearCombination_apply]
    rw [homotopy_eq, boundary_cone, hd, haug, map_zero, zero_smul, sub_zero, sub_zero,
      sub_add_cancel]

/-- Cocycles that differ by the pull-back of a cocycle along a chain map of augmentation zero
have one class. -/
theorem π_eq_of_chainMap {D : List G → Chain k G}
    (hD : ∀ w, boundary (D w) = extendEquivariant D (faces w)) (ha : ∀ w, aug (D w) = 0)
    {n : ℕ} {f : (Fin n → G) → k} (hf : inhomogeneousCochains.d (Rep.trivial k G k) n f = 0)
    {z z' : cocycles (Rep.trivial k G k) n}
    (hz : ∀ x, iCocycles (Rep.trivial k G k) n z x - iCocycles (Rep.trivial k G k) n z' x =
      evalList (listCochain f) (D (List.ofFn x))) :
    π (Rep.trivial k G k) n z = π (Rep.trivial k G k) n z' := by
  have hev : ∀ w : List G, evalList (listCochain f) (D w) =
      evalList (fun x => evalList (listCochain f) (homotopy D x)) (faces w) := fun w => by
    rw [← evalList_extendEquivariant]
    conv_lhs => rw [← boundary_homotopy hD ha w, map_add, evalList_boundary_eq_zero hf, zero_add]
  cases n with
  | zero =>
    congr 1
    refine (ModuleCat.mono_iff_injective (iCocycles _ 0)).1 inferInstance (funext fun x => ?_)
    exact sub_eq_zero.1 ((hz x).trans ((hev _).trans (by simp [faces])))
  | succ n =>
    refine π_eq_of_sub_eq_d (fun y => evalList (listCochain f) (homotopy D (List.ofFn y)))
      (funext fun x => ?_)
    exact (hz x).trans ((hev _).trans (evalList_faces_ofFn
      (fun w => evalList (listCochain f) (homotopy D w)) x))

/-- A combination that vanishes on the lists with an entry one kills their boundaries. -/
theorem linearCombination_faces_eq_zero {M : Type*} [AddCommGroup M] [Module k M] (w : List G) :
    ∀ F : G × List G → M, (∀ γ x, (1 : G) ∈ x → F (γ, x) = 0) → (1 : G) ∈ w →
      linearCombination k F (faces w) = 0 := by
  induction w with
  | nil => intro F _ h; simp at h
  | cons g v ih =>
    intro F hF h
    rw [faces, map_sub, map_sub, linearCombination_single, one_smul,
      linearCombination_cone_translate]
    by_cases hg : g = 1
    · subst hg
      cases v with
      | nil => simp [faces, base]
      | cons a u =>
        rw [faces, map_sub, map_sub, linearCombination_single, one_smul,
          linearCombination_cone_translate]
        have h0 : ∀ (γ : G) (x : List G), F (γ, 1 :: x) = 0 := fun γ x => hF γ _ (by simp)
        have hz : linearCombination k
            (fun b : G × List G => F (1, 1 * (1, a * b.1 :: b.2).1 :: (1, a * b.1 :: b.2).2))
              (faces u) = 0 := by
          simp [linearCombination_apply, h0]
        rw [hz]
        split_ifs <;> first | contradiction | simp [base, h0]
    · have hv : (1 : G) ∈ v := by simpa [Ne.symm hg] using h
      rw [hF _ _ hv, ih (fun b => F (1, g * b.1 :: b.2))
          (fun γ x hx => hF 1 (g * γ :: x) (List.mem_cons_of_mem _ hx)) hv,
        if_neg (List.ne_nil_of_mem hv), map_zero]
      simp

open scoped Classical in
/-- The approximations of the projection onto the normalised chains. -/
def normaliseApprox : ℕ → List G → Chain k G
  | 0, w => if w = [] then base k G else 0
  | n + 1, w =>
    if w = [] then base k G
    else if (1 : G) ∈ w then 0 else cone (extendEquivariant (normaliseApprox n) (faces w))

/-- The projection onto the normalised chains. -/
def normalise (w : List G) : Chain k G := normaliseApprox w.length w

/-- The projection in degree zero. -/
theorem normalise_nil : normalise (k := k) ([] : List G) = base k G := by
  simp [normalise, normaliseApprox]

/-- The projection vanishes on lists with an entry one. -/
theorem normalise_of_mem {w : List G} (h : (1 : G) ∈ w) : normalise (k := k) w = 0 := by
  cases w with
  | nil => simp at h
  | cons g w => simp [normalise, normaliseApprox, h]

/-- The recursion of the projection. -/
theorem normalise_of_not_mem {w : List G} (h0 : w ≠ []) (h : (1 : G) ∉ w) :
    normalise (k := k) w = cone (extendEquivariant normalise (faces w)) := by
  cases w with
  | nil => simp at h0
  | cons g w =>
    rw [normalise, List.length_cons, normaliseApprox, if_neg h0, if_neg h]
    exact congrArg cone (extendEquivariant_faces_congr fun x hx => by
      simp only [List.length_cons, Nat.succ.injEq] at hx
      rw [normalise, hx])

/-- The projection keeps the augmentation. -/
theorem aug_normalise (w : List G) :
    aug (normalise (k := k) w) = if w = [] then 1 else 0 := by
  by_cases h0 : w = []
  · simp [h0, normalise_nil, base]
  · by_cases h : (1 : G) ∈ w
    · simp [normalise_of_mem h, h0]
    · simp [normalise_of_not_mem h0 h, h0]

/-- The projection is a chain map. -/
theorem boundary_normalise :
    ∀ w : List G, boundary (normalise (k := k) w) = extendEquivariant normalise (faces w) := by
  suffices h : ∀ (n : ℕ) (w : List G), w.length = n →
      boundary (normalise (k := k) w) = extendEquivariant normalise (faces w) from
    fun w => h _ w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    by_cases h0 : w = []
    · simp [h0, normalise_nil, base, faces]
    by_cases h : (1 : G) ∈ w
    · rw [normalise_of_mem h, map_zero]
      exact (linearCombination_faces_eq_zero w _
        (fun γ x hx => by simp [normalise_of_mem hx]) h).symm
    have hd : boundary (extendEquivariant (normalise (k := k)) (faces w)) = 0 := by
      rw [boundary_extendEquivariant, extendEquivariant_faces_congr
          (u := fun x => extendEquivariant normalise (faces x)) fun x hx =>
            ih x.length (by omega) x rfl,
        ← extendEquivariant_comp, ← boundary, boundary_faces, map_zero]
    have haug : aug (extendEquivariant (normalise (k := k)) (faces w)) = 0 := by
      rw [aug_extendEquivariant]
      simp only [aug_normalise]
      exact aug_faces w
    rw [normalise_of_not_mem h0 h, boundary_cone, hd, haug, map_zero, zero_smul, sub_zero,
      sub_zero]

/-- **Normalisation**: every class has a cocycle vanishing on the tuples with an entry one. -/
theorem exists_normalised {n : ℕ} (z : cocycles (Rep.trivial k G k) n) :
    ∃ z' : cocycles (Rep.trivial k G k) n,
      π (Rep.trivial k G k) n z' = π (Rep.trivial k G k) n z ∧
        ∀ x : Fin n → G, (∃ i, x i = 1) → iCocycles (Rep.trivial k G k) n z' x = 0 := by
  set f := iCocycles (Rep.trivial k G k) n z with hf
  have hz := d_evalList_chainMap (T := normalise) boundary_normalise (TrivialCup.d_iCocycles z)
  refine ⟨cocyclesMk (A := Rep.trivial k G k)
    (fun x => evalList (listCochain f) (normalise (List.ofFn x))) hz, ?_, fun x hx => ?_⟩
  · refine π_eq_of_chainMap (D := fun w => normalise w - single (1, w) 1) (fun w => ?_)
      (fun w => ?_) (TrivialCup.d_iCocycles z) fun x => ?_
    · rw [map_sub, boundary_normalise, boundary_single, one_smul, translate_one]
      have hid : ∀ c : Chain k G, extendEquivariant (fun x => single (1, x) (1 : k)) c = c :=
        fun c => by
          induction c using Finsupp.induction_linear with
          | zero => simp
          | add c d hc hd => simp [hc, hd]
          | single b r => obtain ⟨γ, x⟩ := b; simp
      conv_lhs => arg 2; rw [← hid (faces w)]
      simp only [extendEquivariant, linearCombination_apply, ← Finsupp.sum_sub, map_sub, smul_sub]
    · simp [aug_normalise]
    · rw [iCocycles_mk]
      simp [hf]
  · obtain ⟨i, hi⟩ := hx
    rw [iCocycles_mk]
    simp [normalise_of_mem (List.mem_ofFn.2 ⟨i, hi⟩)]

end StableMappingClass.ListBar
