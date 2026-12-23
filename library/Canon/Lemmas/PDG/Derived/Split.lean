import Canon.Lemmas.PDG.Derived.ModCategory
import Canon.Lemmas.PDG.Homotopy

/-!
# Split maps with contractible kernel or cokernel

A surjection of p-complexes with a linear section and contractible kernel has a section that
commutes with the differentials and is inverse to it up to homotopy
(`PDG.Mod.exists_homotopyInv_of_section`), and dually for an injection with a linear retraction
and contractible cokernel (`PDG.Mod.exists_homotopyInv_of_retraction`). Conversely a split
injection with an inverse up to homotopy over the ground ring has a contractible cokernel. Thus
in a split exact sequence the injection is a quasi-isomorphism exactly when the cokernel is
contractible (`PDG.isQuasiIso_splitMono_iff`).

The key tool is the homotopy sum `∑ i < p, ∂ⁱ h ∂^(p-1-i)` of an arbitrary map `h`
(`PDG.Mod.homotopySum`), which commutes with the differentials and, in characteristic `p`, is
linear over the algebra if `h` is (`PDG.Mod.homotopySum_smul`).
-/

noncomputable section

open CategoryTheory Finset

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}

namespace Mod

variable {M N P : Mod A}

/-- The iterated differential has degree `i δ`. -/
theorem pow_mem (M : Mod A) (i : ℕ) {e : ℤ} {m : M.carrier} (hm : m ∈ M.grading e) :
    (M.d ^ i) m ∈ M.grading (e + i * δ) := by
  induction i with
  | zero => simpa using hm
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    convert M.map_mem _ _ ih using 2
    push_cast
    ring

/-- A map that commutes with the differentials commutes with their powers. -/
theorem map_d_pow {f : M.carrier → N.carrier} (hf : ∀ m, f (M.d m) = N.d (f m)) (i : ℕ)
    (m : M.carrier) : f ((M.d ^ i) m) = (N.d ^ i) (f m) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', pow_succ', Module.End.mul_apply, hf, ih]; rfl

/-- The homotopy sum `∑ i < p, ∂ⁱ h ∂^(p-1-i)` of a map `h`. -/
def homotopySum (h : M.carrier → N.carrier) (m : M.carrier) : N.carrier :=
  ∑ i ∈ range p, (N.d ^ i) (h ((M.d ^ (p - 1 - i)) m))

/-- A homotopy sum commutes with the differentials. -/
theorem homotopySum_d {h : M.carrier → N.carrier} (h0 : h 0 = 0) (m : M.carrier) :
    homotopySum h (M.d m) = N.d (homotopySum h m) := by
  obtain _ | n := p
  · simp [homotopySum]
  simp only [homotopySum, map_sum, Nat.add_sub_cancel]
  rw [sum_range_succ', sum_range_succ]
  have hM : (M.d ^ (n - 0)) (M.d m) = 0 := by
    rw [Nat.sub_zero, ← Module.End.mul_apply, ← pow_succ, M.pow_eq_zero, LinearMap.zero_apply]
  have hN : ∀ y, N.d ((N.d ^ n) y) = 0 := fun y => by
    rw [← Module.End.mul_apply, ← pow_succ', N.pow_eq_zero, LinearMap.zero_apply]
  rw [hM, h0, map_zero, hN, add_zero, add_zero]
  refine sum_congr rfl fun i hi => ?_
  have hi : i < n := mem_range.mp hi
  rw [pow_succ', Module.End.mul_apply, ← Module.End.mul_apply (M.d ^ (n - (i + 1))) M.d,
    ← pow_succ, show n - (i + 1) + 1 = n - i by omega]

/-- The homotopy sum of a map of degree `-(p-1)δ` has degree zero. -/
theorem homotopySum_mem {h : M.carrier → N.carrier}
    (hh : ∀ i, ∀ m ∈ M.grading i, h m ∈ N.grading (i - ((p : ℤ) - 1) * δ)) (e : ℤ)
    {m : M.carrier} (hm : m ∈ M.grading e) : homotopySum h m ∈ N.grading e := by
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi : i < p := mem_range.mp hi
  have := N.pow_mem i (hh _ _ (M.pow_mem (p - 1 - i) hm))
  rwa [show e + ((p - 1 - i : ℕ) : ℤ) * δ - ((p : ℤ) - 1) * δ + i * δ = e by
    rw [show ((p - 1 - i : ℕ) : ℤ) = (p : ℤ) - 1 - i by omega]; ring] at this

/-- A map that commutes with the differentials passes into a homotopy sum. -/
theorem homotopySum_comp_left {F : Type*} [FunLike F N.carrier P.carrier]
    [AddMonoidHomClass F N.carrier P.carrier] (g : F) (hg : ∀ n, g (N.d n) = P.d (g n))
    (h : M.carrier → N.carrier) (m : M.carrier) :
    g (homotopySum h m) = homotopySum (fun x => g (h x)) m := by
  simp only [homotopySum, map_sum, map_d_pow hg]

/-- A homotopy sum after a map that commutes with the differentials. -/
theorem homotopySum_comp_right {g : M.carrier → N.carrier} (hg : ∀ m, g (M.d m) = N.d (g m))
    (h : N.carrier → P.carrier) (m : M.carrier) :
    homotopySum h (g m) = homotopySum (fun x => h (g x)) m := by
  simp only [homotopySum, map_d_pow hg]

variable [Fact p.Prime] [CharP k p]

/-- In characteristic `p` the homotopy sum of a linear map over the algebra is linear. -/
theorem homotopySum_smul (h : M.carrier →ₗ[A.carrier] N.carrier) (a : A.carrier) (m : M.carrier) :
    homotopySum h (a • m) = a • homotopySum h m := by
  have hsum : ∀ x, homotopySum h x =
      (∑ i ∈ range p, (N.d ^ (p - 1 - i)).comp ((h.restrictScalars k).comp (M.d ^ i))) x :=
    fun x => by
      rw [LinearMap.sum_apply, homotopySum, ← sum_range_reflect]
      refine sum_congr rfl fun i hi => ?_
      rw [show p - 1 - (p - 1 - i) = i by have := mem_range.mp hi; omega]
      rfl
  rw [hsum, hsum]
  exact PComplex.sum_homotopy_smul (dM := M.d) (dN := N.d) (h := h.restrictScalars k) Fact.out
    (CharP.cast_eq_zero k p) M.leibniz N.leibniz (map_smul h) a m

omit [Fact p.Prime] [CharP k p] in
/-- Over the ground ring every homotopy sum of a linear map is linear. -/
theorem homotopySum_smul_base (h : M.carrier →ₗ[k] N.carrier) (a : k) (m : M.carrier) :
    homotopySum h (a • m) = a • homotopySum h m := by
  simp [homotopySum, smul_sum]

omit [Fact p.Prime] [CharP k p] in
/-- A homotopy sum as a linear map. -/
theorem exists_linearMap_homotopySum {R : Type*} [Ring R] [Module R M.carrier] [Module R N.carrier]
    (h : M.carrier →ₗ[R] N.carrier)
    (hR : ∀ (a : R) m, homotopySum h (a • m) = a • homotopySum h m) :
    ∃ e : M.carrier →ₗ[R] N.carrier, ∀ m, e m = homotopySum h m :=
  ⟨{ toFun := homotopySum h
     map_add' := fun x y => by simp [homotopySum, sum_add_distrib]
     map_smul' := hR }, fun _ => rfl⟩

section Split

omit [Fact p.Prime] [CharP k p]

variable {R : Type*} [Ring R] {X Y : Mod A} [Module R X.carrier] [Module R Y.carrier]

/-- A surjection with a linear section whose kernel is contractible has a section that commutes
with the differentials and is inverse to it up to homotopy. -/
theorem exists_homotopyInv_of_section (π : X.carrier →ₗ[R] Y.carrier)
    (hπ : ∀ i, ∀ x ∈ X.grading i, π x ∈ Y.grading i) (hπd : ∀ x, π (X.d x) = Y.d (π x))
    (s : Y.carrier →ₗ[R] X.carrier) (hs : ∀ i, ∀ y ∈ Y.grading i, s y ∈ X.grading i)
    (hsπ : ∀ y, π (s y) = y) (h : X.carrier →ₗ[R] X.carrier)
    (hh : ∀ i, ∀ x ∈ X.grading i, h x ∈ X.grading (i - ((p : ℤ) - 1) * δ))
    (hπh : ∀ x, π (h x) = 0) (hker : ∀ x, π x = 0 → homotopySum h x = x)
    (hR : ∀ (f : X.carrier →ₗ[R] X.carrier) (a : R) x,
      homotopySum f (a • x) = a • homotopySum f x) :
    ∃ j : Y.carrier →ₗ[R] X.carrier, (∀ i, ∀ y ∈ Y.grading i, j y ∈ X.grading i) ∧
      (∀ y, j (Y.d y) = X.d (j y)) ∧ (∀ y, π (j y) = y) ∧
      IsNullHomotopic R (M := X) (N := X) fun x => j (π x) - x := by
  let h' := h - h.comp (s.comp π)
  have hh' : ∀ i, ∀ x ∈ X.grading i, h' x ∈ X.grading (i - ((p : ℤ) - 1) * δ) := fun i x hx =>
    sub_mem (hh i x hx) (hh i _ (hs i _ (hπ i x hx)))
  obtain ⟨e, he⟩ := exists_linearMap_homotopySum h' (hR h')
  have he0 : ∀ x, π (e x) = 0 := fun x => by
    rw [he, homotopySum_comp_left π hπd]
    exact sum_eq_zero fun i _ => by simp [h', hπh]
  have hek : ∀ x, π x = 0 → e x = x := fun x hx => by
    rw [he]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (hker x hx)
    simp [h', map_d_pow hπd, hx]
  have hfac : ∀ x, s (π x) - e (s (π x)) = x - e x := fun x => by
    have := hek (x - s (π x)) (by simp [hsπ])
    rw [map_sub] at this
    linear_combination (norm := module) this
  refine ⟨s - e.comp s, fun i y hy => sub_mem (hs i y hy) ?_, fun y => ?_, fun y => ?_, ?_⟩
  · rw [LinearMap.comp_apply, he]
    exact homotopySum_mem hh' i (hs i y hy)
  · obtain ⟨x, rfl⟩ : ∃ x, π x = y := ⟨s y, hsπ y⟩
    simp only [← hπd, LinearMap.sub_apply, LinearMap.comp_apply]
    rw [hfac, hfac, map_sub, he, he, homotopySum_d (map_zero h')]
  · simp [hsπ, he0]
  · exact IsNullHomotopic.neg (f := e) ⟨h', hh', he⟩ |>.congr fun x => by simp [hfac]

/-- An injection with a linear retraction whose cokernel is contractible has a retraction that
commutes with the differentials and is inverse to it up to homotopy. -/
theorem exists_homotopyInv_of_retraction (ι : X.carrier →ₗ[R] Y.carrier)
    (hιd : ∀ x, ι (X.d x) = Y.d (ι x))
    (r : Y.carrier →ₗ[R] X.carrier) (hr : ∀ i, ∀ y ∈ Y.grading i, r y ∈ X.grading i)
    (hrι : ∀ x, r (ι x) = x) (h : Y.carrier →ₗ[R] Y.carrier)
    (hh : ∀ i, ∀ y ∈ Y.grading i, h y ∈ Y.grading (i - ((p : ℤ) - 1) * δ))
    (hhι : ∀ x, h (ι x) = 0) (hcoker : ∀ y, ∃ x, homotopySum h y - y = ι x)
    (hR : ∀ (f : Y.carrier →ₗ[R] Y.carrier) (a : R) y,
      homotopySum f (a • y) = a • homotopySum f y) :
    ∃ q : Y.carrier →ₗ[R] X.carrier, (∀ i, ∀ y ∈ Y.grading i, q y ∈ X.grading i) ∧
      (∀ y, q (Y.d y) = X.d (q y)) ∧ (∀ x, q (ι x) = x) ∧
      IsNullHomotopic R (M := Y) (N := Y) fun y => ι (q y) - y := by
  obtain ⟨e, he⟩ := exists_linearMap_homotopySum h (hR h)
  have heι : ∀ x, e (ι x) = 0 := fun x => by
    rw [he, homotopySum_comp_right hιd]
    exact sum_eq_zero fun i _ => by simp [hhι]
  have hfac : ∀ y, ι (r (y - e y)) = y - e y := fun y => by
    obtain ⟨x, hx⟩ := hcoker y
    rw [he, show y - homotopySum h y = ι (-x) by rw [map_neg, ← hx, neg_sub], hrι]
  have hinj : Function.Injective ι := fun a b hab => by rw [← hrι a, hab, hrι]
  refine ⟨r.comp (LinearMap.id - e), fun i y hy => hr i _ (sub_mem hy ?_), fun y => hinj ?_,
    fun x => ?_, ?_⟩
  · rw [he]
    exact homotopySum_mem hh i hy
  · simp only [hιd, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [hfac, hfac, map_sub, he, he, homotopySum_d (map_zero h)]
  · simp [heι, hrι]
  · exact IsNullHomotopic.neg (f := e) ⟨h, hh, he⟩ |>.congr fun y => by
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
      rw [hfac, sub_sub_cancel_left]

end Split

omit [Fact p.Prime] [CharP k p] in
/-- A split injection with an inverse up to homotopy over the ground ring has a retraction that
commutes with the differentials and is inverse to it up to homotopy. -/
theorem exists_homotopyInv_retraction {X Y : Mod A} {ι : X ⟶ Y}
    {r : Y.carrier →ₗ[k] X.carrier} (hr : ∀ i, ∀ y ∈ Y.grading i, r y ∈ X.grading i)
    (hrι : ∀ x, r (ι.toLinearMap x) = x) (hι : IsQuasiIso ι) :
    ∃ q : Y.carrier →ₗ[k] X.carrier, (∀ i, ∀ y ∈ Y.grading i, q y ∈ X.grading i) ∧
      (∀ y, q (Y.d y) = X.d (q y)) ∧ (∀ x, q (ι.toLinearMap x) = x) ∧
      IsNullHomotopic k (M := Y) (N := Y) fun y => ι.toLinearMap (q y) - y := by
  obtain ⟨g, hg, hgd, ⟨a, ha, ha'⟩, hb⟩ := hι
  have hae : ∀ i, ∀ y ∈ Y.grading i, (a.comp r) y ∈ X.grading (i - ((p : ℤ) - 1) * δ) :=
    fun i y hy => ha i _ (hr i y hy)
  obtain ⟨e, he⟩ := exists_linearMap_homotopySum (a.comp r) (homotopySum_smul_base _)
  refine ⟨g - e, fun i y hy => sub_mem (hg i y hy) ?_, fun y => ?_, fun x => ?_, ?_⟩
  · rw [he]
    exact homotopySum_mem hae i hy
  · simp only [LinearMap.sub_apply, hgd, he, homotopySum_d (map_zero (a.comp r)), map_sub]
  · rw [LinearMap.sub_apply, he, homotopySum_comp_right ι.map_d,
      show homotopySum (fun z => (a.comp r) (ι.toLinearMap z)) x = g (ι.toLinearMap x) - x from
        (sum_congr rfl fun i _ => by simp [hrι]).trans (ha' x).symm, sub_sub_cancel]
  · exact (IsNullHomotopic.sub hb (IsNullHomotopic.comp_left (f := e) ⟨a.comp r, hae, he⟩
      (Hom.base ι) ι.map_mem ι.map_d)).congr fun y => by simp [sub_right_comm]

end Mod

section SplitExact

variable {X Y C : Mod A} {ι : X ⟶ Y} {v : Y ⟶ C} {r : Y.carrier →ₗ[k] X.carrier}
  {σ : C.carrier →ₗ[k] Y.carrier}

/-- In a split exact sequence of p-complexes the injection is a quasi-isomorphism exactly when
the cokernel is contractible. -/
theorem isQuasiIso_splitMono_iff (hr : ∀ i, ∀ y ∈ Y.grading i, r y ∈ X.grading i)
    (hσ : ∀ i, ∀ c ∈ C.grading i, σ c ∈ Y.grading i) (hrι : ∀ x, r (ι.toLinearMap x) = x)
    (hvσ : ∀ c, v.toLinearMap (σ c) = c)
    (hsum : ∀ y, ι.toLinearMap (r y) + σ (v.toLinearMap y) = y) :
    IsQuasiIso ι ↔ IsNullHomotopic k (M := C) (N := C) fun c => c := by
  have hvι : ∀ x, v.toLinearMap (ι.toLinearMap x) = 0 := fun x => by
    have h := hsum (ι.toLinearMap x)
    rw [hrι, add_eq_left] at h
    rw [← hvσ (v.toLinearMap (ι.toLinearMap x)), h, map_zero]
  constructor
  · intro hι
    obtain ⟨q, hq, hqd, hqι, ⟨b, hb, hb'⟩⟩ := Mod.exists_homotopyInv_retraction hr hrι hι
    let w := LinearMap.id - (Mod.Hom.base ι).comp q
    have hwd : ∀ y, w (Y.d y) = Y.d (w y) := fun y => by simp [w, hqd, ι.map_d]
    have hw : ∀ y, v.toLinearMap (w y) = v.toLinearMap y := fun y => by simp [w, hvι]
    have hσv : ∀ y, w (σ (v.toLinearMap y)) = w y := fun y => by
      rw [← sub_eq_of_eq_add' (hsum y).symm, map_sub]
      simp [w, hqι]
    refine ⟨((Mod.Hom.base v).comp ((-b).comp w)).comp σ,
      fun i c hc => v.map_mem _ _ (neg_mem (hb i _ (sub_mem (hσ i c hc)
        (ι.map_mem i _ (hq i _ (hσ i c hc)))))), fun c => ?_⟩
    have hneg : ∀ y, Mod.homotopySum (-b) y = w y := fun y => by
      have := hb' y
      calc Mod.homotopySum (-b) y = -(ι.toLinearMap (q y) - y) := by
            simp [this, Mod.homotopySum]
        _ = w y := by simp [w]
    obtain ⟨y, rfl⟩ : ∃ y, v.toLinearMap y = c := ⟨σ c, hvσ c⟩
    calc v.toLinearMap y = v.toLinearMap (Mod.homotopySum (-b) (w y)) := by rw [hneg, hw, hw]
      _ = Mod.homotopySum (fun z => v.toLinearMap ((-b) (w z))) y := by
        rw [Mod.homotopySum_comp_right hwd, Mod.homotopySum_comp_left v.toLinearMap v.map_d]
      _ = Mod.homotopySum (((Mod.Hom.base v).comp ((-b).comp w)).comp σ) (v.toLinearMap y) := by
        rw [Mod.homotopySum_comp_right v.map_d]
        exact sum_congr rfl fun i _ => by simp [hσv]
  · rintro ⟨h, hh, hh'⟩
    obtain ⟨q, hq, hqd, hqι, hq'⟩ := Mod.exists_homotopyInv_of_retraction
      (Mod.Hom.base ι) ι.map_d r hr hrι (σ.comp (h.comp (Mod.Hom.base v)))
      (fun i y hy => hσ _ _ (hh i _ (v.map_mem i y hy)))
      (fun x => by simp [hvι])
      (fun y => ⟨r (Mod.homotopySum (σ.comp (h.comp (Mod.Hom.base v))) y - y), by
        set z := Mod.homotopySum (σ.comp (h.comp (Mod.Hom.base v))) y - y
        have hz : v.toLinearMap z = 0 := by
          rw [map_sub, Mod.homotopySum_comp_left v.toLinearMap v.map_d, sub_eq_zero]
          refine ((sum_congr rfl fun i _ => ?_).trans (hh' (v.toLinearMap y)).symm)
          simp [hvσ, v.map_pow]
        have h' := hsum z
        rw [hz, map_zero, add_zero] at h'
        exact h'.symm⟩)
      Mod.homotopySum_smul_base
    exact ⟨q, hq, hqd, IsNullHomotopic.zero.congr fun x => by
      simp [show ∀ x, q (ι.toLinearMap x) = x from hqι], hq'⟩

/-- In a split exact sequence of p-complexes with contractible kernel the surjection is a
quasi-isomorphism. -/
theorem isQuasiIso_splitEpi (hr : ∀ i, ∀ y ∈ Y.grading i, r y ∈ X.grading i)
    (hσ : ∀ i, ∀ c ∈ C.grading i, σ c ∈ Y.grading i) (hrι : ∀ x, r (ι.toLinearMap x) = x)
    (hvσ : ∀ c, v.toLinearMap (σ c) = c)
    (hsum : ∀ y, ι.toLinearMap (r y) + σ (v.toLinearMap y) = y)
    (hX : IsNullHomotopic k (M := X) (N := X) fun x => x) : IsQuasiIso v := by
  have hvι : ∀ x, v.toLinearMap (ι.toLinearMap x) = 0 := fun x => by
    have h := hsum (ι.toLinearMap x)
    rw [hrι, add_eq_left] at h
    rw [← hvσ (v.toLinearMap (ι.toLinearMap x)), h, map_zero]
  obtain ⟨a, ha, ha'⟩ := hX
  obtain ⟨j, hj, hjd, hjv, hj'⟩ := Mod.exists_homotopyInv_of_section
    (Mod.Hom.base v) v.map_mem v.map_d σ hσ hvσ ((Mod.Hom.base ι).comp (a.comp r))
    (fun i y hy => ι.map_mem _ _ (ha i _ (hr i y hy))) (fun y => by simp [hvι])
    (fun y hy => by
      have hy' : ι.toLinearMap (r y) = y := by simpa [show v.toLinearMap y = 0 from hy] using hsum y
      rw [← hy', Mod.homotopySum_comp_right ι.map_d]
      refine Eq.trans ?_ (congrArg ι.toLinearMap (ha' (r y)).symm)
      rw [map_sum]
      exact sum_congr rfl fun i _ => by simp [← ι.map_pow, hrι])
    Mod.homotopySum_smul_base
  exact ⟨j, hj, hjd, hj', IsNullHomotopic.zero.congr fun c => by
    simp [show ∀ c, v.toLinearMap (j c) = c from hjv]⟩

end SplitExact

end PDG
