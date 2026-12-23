import Canon.Algebra.PDG.Triangle
import Canon.Lemmas.PDG.Derived.Split

/-!
# Cones up to homotopy

The inclusion of the target into a cone composes with the morphism to a null-homotopic map, and
morphisms killed up to homotopy by it extend to the cone (`PDG.Mod.exists_coneIncl_comp_eq`).
Cones of homotopic morphisms are isomorphic (`PDG.Mod.nonempty_cone_iso_of_homotopic`), the cone
of an identity is contractible, and for a sequence split over the algebra the cone of the
injection is the third module in the homotopy category (`PDG.Mod.exists_isIso_of_split`). A
morphism is a quasi-isomorphism exactly when its cone is contractible over the ground ring
(`PDG.isQuasiIso_iff_cone`).
-/

noncomputable section

open CategoryTheory Finset

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ}

namespace Mod

variable {M N Z : Mod A}

/-- The commutator of a linear map with the differentials. -/
def commD (h : M.carrier →ₗ[k] N.carrier) : M.carrier →ₗ[k] N.carrier :=
  N.d.comp h - h.comp M.d

/-- The commutator with the differentials, linear over the algebra by the Leibniz rule. -/
def commA (h : M.carrier →ₗ[A.carrier] N.carrier) : M.carrier →ₗ[A.carrier] N.carrier where
  toFun m := N.d (h m) - h (M.d m)
  map_add' x y := by simp only [map_add]; abel
  map_smul' a m := by
    simp only [map_smul, M.leibniz, N.leibniz, map_add, smul_sub, RingHom.id_apply]
    abel

/-- Iterated commutators over the algebra are those over the ground ring. -/
theorem restrictScalars_commA_iterate (h : M.carrier →ₗ[A.carrier] N.carrier) (j : ℕ) :
    (commA^[j] h).restrictScalars k = commD^[j] (h.restrictScalars k) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ', Function.iterate_succ', Function.comp_apply,
      Function.comp_apply, ← ih]; rfl

/-- An iterated commutator with the differentials has the degree raised by `j δ`. -/
theorem commA_iterate_mem {h : M.carrier →ₗ[A.carrier] N.carrier} {c : ℤ}
    (hh : ∀ i, ∀ m ∈ M.grading i, h m ∈ N.grading (i + c)) (j : ℕ) (i : ℤ) (m : M.carrier)
    (hm : m ∈ M.grading i) : commA^[j] h m ∈ N.grading (i + c + j * δ) := by
  induction j generalizing i m with
  | zero => simpa using hh i m hm
  | succ j ih =>
    rw [Function.iterate_succ', Function.comp_apply]
    refine sub_mem ?_ ?_
    · convert N.map_mem _ _ (ih i m hm) using 2
      push_cast
      ring
    · convert ih _ _ (M.map_mem i m hm) using 2
      push_cast
      ring

variable [Fact p.Prime] [CharP k p]

/-- The homotopy sum is the `(p - 1)`-st iterated commutator with the differentials. -/
theorem homotopySum_eq_commD (h : M.carrier →ₗ[k] N.carrier) (m : M.carrier) :
    homotopySum h m = commD^[p - 1] h m := by
  rw [show commD^[p - 1] h = _ from
    (PComplex.sum_homotopy_eq_iterate M.d N.d Fact.out (CharP.cast_eq_zero k p) h).symm,
    LinearMap.sum_apply, homotopySum, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [show p - 1 - (p - 1 - i) = i by have := mem_range.mp hi; omega]
  rfl

/-- The homotopy sum of a map linear over the algebra as an iterated commutator. -/
theorem homotopySum_eq_commA (h : M.carrier →ₗ[A.carrier] N.carrier) (m : M.carrier) :
    homotopySum h m = commA^[p - 1] h m := by
  rw [← LinearMap.restrictScalars_apply k (commA^[p - 1] h), restrictScalars_commA_iterate,
    ← homotopySum_eq_commD]
  rfl

/-- The first component of the differential of a cone. -/
theorem cone_d_fst (u : M ⟶ N) (x : (cone u).carrier) :
    ((cone u).d x).1 =
      N.d x.1 + ∑ i : Fin (p - 1), if i.val + 1 = p - 1 then u.toLinearMap (x.2 i) else 0 :=
  rfl

/-- The other components of the differential of a cone. -/
theorem cone_d_snd (u : M ⟶ N) (x : (cone u).carrier) (i : Fin (p - 1)) :
    ((cone u).d x).2 i =
      M.d (x.2 i) + if _ : (i : ℕ) = 0 then 0 else x.2 ⟨i - 1, by omega⟩ :=
  rfl

omit [Fact p.Prime] [CharP k p] in
/-- Reindexing a sum against a shifted family. -/
theorem sum_shift {q : ℕ} {V W : Type*} [AddCommMonoid V] [AddCommMonoid W] (g : ℕ → V → W)
    (hg : ∀ i, g i 0 = 0) (x : Fin q → V) :
    ∑ i : Fin q, g (i + 1) (x i) =
      (∑ i : Fin q, g i (if _ : (i : ℕ) = 0 then 0 else x ⟨i - 1, by omega⟩)) +
        ∑ i : Fin q, if i.val + 1 = q then g q (x i) else 0 := by
  obtain _ | r := q
  · simp
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp [hg, Nat.ne_of_lt]
  rfl

/-- The combination of the iterated commutators of `H` on the components of a cone. -/
def coneSum (H : M.carrier →ₗ[A.carrier] Z.carrier) :
    (Fin (p - 1) → M.carrier) →ₗ[A.carrier] Z.carrier :=
  ∑ i : Fin (p - 1), (commA^[(i : ℕ)] H).comp (LinearMap.proj i)

/-- How `coneSum` commutes with the differentials. -/
theorem d_coneSum (u : M ⟶ N) (H : M.carrier →ₗ[A.carrier] Z.carrier) (x : (cone u).carrier) :
    Z.d (coneSum H x.2) = coneSum H ((cone u).d x).2 +
      ∑ i : Fin (p - 1), if i.val + 1 = p - 1 then commA^[p - 1] H (x.2 i) else 0 := by
  have hstep : ∀ (i : ℕ) m, Z.d (commA^[i] H m) = commA^[i] H (M.d m) + commA^[i + 1] H m :=
    fun i m => by
      rw [Function.iterate_succ', Function.comp_apply]
      exact (add_sub_cancel _ _).symm
  simp only [coneSum, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum,
    hstep, cone_d_snd, map_add, sum_add_distrib]
  rw [sum_shift (fun i m => commA^[i] H m) (fun i => map_zero _) x.2, add_assoc]

/-- The combination of iterated commutators has degree zero. -/
theorem coneSum_mem {H : M.carrier →ₗ[A.carrier] Z.carrier}
    (hH : ∀ i, ∀ m ∈ M.grading i, H m ∈ Z.grading (i - ((p : ℤ) - 1) * δ)) (u : M ⟶ N) (e : ℤ)
    {x : (cone u).carrier} (hx : x ∈ (cone u).grading e) : coneSum H x.2 ∈ Z.grading e := by
  simp only [coneSum, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  have := commA_iterate_mem (c := -(((p : ℤ) - 1) * δ))
    (fun i m hm => by simpa [sub_eq_add_neg] using hH i m hm) i _ _
    (Submodule.mem_pi.1 (Submodule.mem_prod.1 hx).2 i (Set.mem_univ i))
  rwa [show e + ((p : ℤ) - 1 - i) * δ + -(((p : ℤ) - 1) * δ) + i * δ = e by ring] at this

/-- The morphism out of a cone given by `f` on the target and a homotopy `H` of `u ≫ f` to
zero. -/
def coneDesc (u : M ⟶ N) (f : N ⟶ Z) (H : M.carrier →ₗ[A.carrier] Z.carrier)
    (hH : ∀ i, ∀ m ∈ M.grading i, H m ∈ Z.grading (i - ((p : ℤ) - 1) * δ))
    (hHu : ∀ m, f.toLinearMap (u.toLinearMap m) = homotopySum H m) : cone u ⟶ Z where
  toLinearMap := f.toLinearMap.comp (LinearMap.fst A.carrier N.carrier (Fin (p - 1) → M.carrier)) +
    (coneSum H).comp (LinearMap.snd A.carrier N.carrier (Fin (p - 1) → M.carrier))
  map_mem e x hx := add_mem (f.map_mem e _ (Submodule.mem_prod.1 hx).1) (coneSum_mem hH u e hx)
  map_d x := by
    change f.toLinearMap ((cone u).d x).1 + coneSum H ((cone u).d x).2 =
      Z.d (f.toLinearMap x.1 + coneSum H x.2)
    simp only [cone_d_fst, map_add, map_sum, apply_ite f.toLinearMap, map_zero, f.map_d, hHu,
      homotopySum_eq_commA, d_coneSum u H]
    abel

/-- The morphism out of a cone restricts to the given one. -/
@[simp]
theorem coneIncl_coneDesc (u : M ⟶ N) (f : N ⟶ Z) (H : M.carrier →ₗ[A.carrier] Z.carrier) (hH)
    (hHu) : coneIncl u ≫ coneDesc u f H hH hHu = f := by
  ext n
  change f.toLinearMap n + coneSum H 0 = f.toLinearMap n
  rw [map_zero, add_zero]

/-- A morphism whose composite with `u` is null-homotopic extends to the cone of `u`. -/
theorem exists_coneIncl_comp_eq (u : M ⟶ N) (f : N ⟶ Z)
    (h : IsNullHomotopic A.carrier (M := M) (N := Z) fun m => (u ≫ f).toLinearMap m) :
    ∃ g : cone u ⟶ Z, coneIncl u ≫ g = f := by
  obtain ⟨H, hH, hHu⟩ := h
  exact ⟨coneDesc u f H hH hHu, coneIncl_coneDesc u f H hH hHu⟩

/-- The composite of a morphism and the inclusion into its cone is null-homotopic. -/
theorem isNullHomotopic_comp_coneIncl (u : M ⟶ N) :
    IsNullHomotopic A.carrier (M := M) (N := cone u) fun m => (u ≫ coneIncl u).toLinearMap m := by
  have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let e₀ : M.carrier →ₗ[A.carrier] N.carrier × (Fin (p - 1) → M.carrier) :=
    (LinearMap.inr A.carrier N.carrier (Fin (p - 1) → M.carrier)).comp
      (LinearMap.single A.carrier (fun _ => M.carrier) ⟨0, by omega⟩)
  have he₀ : ∀ m, e₀ m = (0, Pi.single ⟨0, by omega⟩ m) := fun _ => rfl
  refine ⟨e₀, fun i m hm => Submodule.mem_prod.2
    ⟨zero_mem _, Submodule.mem_pi.2 fun l _ => ?_⟩, fun m => ?_⟩
  · change (Pi.single (M := fun _ : Fin (p - 1) => M.carrier) ⟨0, by omega⟩ m) l ∈ _
    rcases eq_or_ne l ⟨0, by omega⟩ with rfl | hl
    · simpa using hm
    · rw [Pi.single_eq_of_ne hl]
      exact zero_mem _
  have hD : ∀ m, coneDiag M N (e₀ m) = e₀ (M.d m) := fun m => by
    rw [he₀, he₀]
    refine Prod.ext (map_zero N.d) (funext fun i => ?_)
    change M.d (Pi.single (M := fun _ : Fin (p - 1) => M.carrier) ⟨0, by omega⟩ m i) =
      Pi.single (M := fun _ : Fin (p - 1) => M.carrier) ⟨0, by omega⟩ (M.d m) i
    rcases eq_or_ne i ⟨0, by omega⟩ with rfl | hi
    · simp
    · simp [hi]
  let e₁ : M.carrier →ₗ[A.carrier] (cone u).carrier := e₀
  have hit : ∀ (j : ℕ) m, commA^[j] e₁ m = (coneStep u ^ j) (e₀ m) := fun j => by
    induction j with
    | zero => intro m; rfl
    | succ j ih =>
      intro m
      rw [Function.iterate_succ_apply']
      change (cone u).d (commA^[j] e₁ m) - commA^[j] e₁ (M.d m) = _
      rw [ih, ih, ← hD, pow_succ']
      change coneDiag M N ((coneStep u ^ j) (e₀ m)) + coneStep u ((coneStep u ^ j) (e₀ m)) -
        (coneStep u ^ j) (coneDiag M N (e₀ m)) = _
      rw [← Module.End.mul_apply (coneDiag M N), ((commute_coneDiag_coneStep u).pow_right j).eq]
      exact add_sub_cancel_left _ _
  refine Eq.trans ?_ (((homotopySum_eq_commA e₁ m).trans (hit _ m)).symm)
  change (u.toLinearMap m, (0 : Fin (p - 1) → M.carrier)) = (coneStep u ^ (p - 1)) (e₀ m)
  have hmid : ∀ (j : ℕ) (hj : j < p - 1),
      (coneStep u ^ j) (e₀ m) = ((0 : N.carrier), Pi.single ⟨j, hj⟩ m) := fun j => by
    induction j with
    | zero => intro; rfl
    | succ j ih =>
      intro hj
      rw [pow_succ', Module.End.mul_apply, ih (by omega)]
      refine Prod.ext ?_ (funext fun i => ?_)
      · simp only [coneStep, LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with h
        · simp [Fin.ext_iff, show (i : ℕ) ≠ j by omega]
        · rfl
      · simp only [coneStep, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff]
        split_ifs <;> first | rfl | omega
  rw [show coneStep u ^ (p - 1) = coneStep u * coneStep u ^ (p - 2) from
      (congrArg (coneStep u ^ ·) (show p - 1 = p - 2 + 1 by omega)).trans (pow_succ' _ _),
    Module.End.mul_apply, hmid (p - 2) (by omega)]
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [coneStep, LinearMap.coe_mk, AddHom.coe_mk]
    rw [sum_eq_single ⟨p - 2, by omega⟩]
    · simp [show p - 2 + 1 = p - 1 by omega]
    · intro i _ hi
      simp [hi]
    · simp
  · simp only [coneStep, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | omega

/-- The cone of an identity is contractible. -/
theorem isNullHomotopic_cone_id (M : Mod A) :
    IsNullHomotopic A.carrier (M := cone (𝟙 M)) (N := cone (𝟙 M)) fun x => x := by
  have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let φ : Fin (p - 1) → (M.carrier × (Fin (p - 1) → M.carrier)) →ₗ[A.carrier] M.carrier :=
    fun j => if h : (j : ℕ) + 1 < p - 1 then
      (LinearMap.proj (⟨j + 1, h⟩ : Fin (p - 1))).comp (LinearMap.snd A.carrier _ _)
      else LinearMap.fst A.carrier _ _
  let L : Module.End A.carrier (M.carrier × (Fin (p - 1) → M.carrier)) :=
    (LinearMap.inr A.carrier M.carrier (Fin (p - 1) → M.carrier)).comp
      (LinearMap.pi fun j => -(((j : ℕ) + 1) • φ j))
  let d : Module.End k (M.carrier × (Fin (p - 1) → M.carrier)) :=
    coneDiag M M + coneStep (𝟙 M)
  have hpow : ∀ (n : ℕ) x, ((L.restrictScalars k : Module.End k _) ^ n) x = (L ^ n) x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ', pow_succ', Module.End.mul_apply, ih]; rfl
  have hzero : ∀ n : M.carrier, p • n = 0 := fun n => by
    rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]
  have hφd : ∀ (j : Fin (p - 1)) x, φ j (d x) = M.d (φ j x) + x.2 j := fun j x => by
    simp only [φ, d]
    split_ifs with h
    · simp [coneDiag, coneStep]
    · simp only [LinearMap.add_apply, LinearMap.fst_apply, Prod.fst_add]
      refine congrArg (M.d x.1 + ·) ?_
      simp only [coneStep, LinearMap.coe_mk, AddHom.coe_mk]
      rw [sum_eq_single j]
      · rw [if_pos (by omega)]; rfl
      · intro i _ hi
        rw [if_neg fun h' => hi (Fin.ext (by omega))]
      · simp
  have hL : d * L.restrictScalars k - L.restrictScalars k * d = 1 := by
    refine LinearMap.ext fun x => Prod.ext ?_ (funext fun i => ?_)
    · simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.coe_restrictScalars]
      change M.d 0 + (∑ i : Fin (p - 1), if i.val + 1 = p - 1 then
        -((i.val + 1) • φ i x) else 0) - 0 = x.1
      rw [map_zero, zero_add, sub_zero, sum_eq_single ⟨p - 2, by omega⟩]
      · rw [if_pos (by simp only; omega)]
        have hφ : φ ⟨p - 2, by omega⟩ x = x.1 := by
          simp only [φ]
          rw [dif_neg (by omega)]
          rfl
        rw [hφ]
        refine neg_eq_of_add_eq_zero_left ?_
        rw [← succ_nsmul', show p - 2 + 1 + 1 = p by omega, hzero]
      · intro j _ hj
        rw [if_neg fun h => hj (Fin.ext (by simp only; omega))]
      · simp
    · change M.d (-((i.val + 1) • φ i x)) + (if h : (i : ℕ) = 0 then 0 else
        -((i.val - 1 + 1) • φ ⟨i - 1, by omega⟩ x)) - -((i.val + 1) • φ i (d x)) = x.2 i
      rw [hφd, smul_add, map_neg, map_nsmul, succ_nsmul (x.2 i)]
      split_ifs with h
      · simp [h]
      · have hφ : φ ⟨i - 1, by omega⟩ x = x.2 i := by
          simp only [φ]
          rw [dif_pos (by omega)]
          exact congrArg x.2 (Fin.ext (by simp only; omega))
        rw [hφ, show i.val - 1 + 1 = i.val by omega]
        abel
  have hmem : ∀ (n : ℕ) (e : ℤ), ∀ x ∈ coneGrading M M e,
      (L ^ n) x ∈ coneGrading M M (e - n * δ) := by
    intro n
    induction n with
    | zero => intro e x hx; simpa using hx
    | succ n ih =>
      intro e x hx
      rw [pow_succ', Module.End.mul_apply]
      refine Submodule.mem_prod.2 ⟨zero_mem _, Submodule.mem_pi.2 fun j _ => neg_mem ?_⟩
      refine nsmul_mem ?_ _
      obtain ⟨h₁, h₂⟩ := Submodule.mem_prod.1 (ih e x hx)
      simp only [φ]
      split_ifs with h
      · have := Submodule.mem_pi.1 h₂ ⟨j + 1, h⟩ (Set.mem_univ _)
        rwa [show e - (n : ℤ) * δ + ((p : ℤ) - 1 - ((j + 1 : ℕ) : ℤ)) * δ =
          e - ((n + 1 : ℕ) : ℤ) * δ + ((p : ℤ) - 1 - (j : ℤ)) * δ by push_cast; ring] at this
      · rwa [show e - (n : ℤ) * δ = e - ((n + 1 : ℕ) : ℤ) * δ + ((p : ℤ) - 1 - (j : ℤ)) * δ by
          rw [show (j : ℤ) = p - 2 by omega]; push_cast; ring] at h₁
  refine ⟨-(L ^ (p - 1)), fun e x hx => neg_mem ?_, fun x => ?_⟩
  · have := hmem (p - 1) e x hx
    rwa [show ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 by omega] at this
  · have := (LinearMap.sum_apply _ _ x).symm.trans (LinearMap.congr_fun
      (PComplex.sum_homotopy_of_commutator_eq_one Fact.out (CharP.cast_eq_zero k p) d hL) x)
    rw [← sum_range_reflect] at this
    refine this.symm.trans (sum_congr rfl fun i hi => ?_)
    rw [show p - 1 - (p - 1 - i) = i by have := mem_range.mp hi; omega]
    exact congrArg (d ^ i) (congrArg Neg.neg (hpow _ _))

/-- Homotopic morphisms have isomorphic cones. -/
theorem nonempty_cone_iso_of_homotopic {u u' : M ⟶ N} (h : homotopic A u u') :
    Nonempty (cone u ≅ cone u') := by
  obtain ⟨H, hH, hHu⟩ := h
  have hu : ∀ m, commA^[p - 1] H m = u.toLinearMap m - u'.toLinearMap m := fun m =>
    (homotopySum_eq_commA H m).symm.trans (hHu m).symm
  let c := (coneSum H).comp (LinearMap.snd A.carrier N.carrier (Fin (p - 1) → M.carrier))
  let f : (N.carrier × (Fin (p - 1) → M.carrier)) →ₗ[A.carrier]
      N.carrier × (Fin (p - 1) → M.carrier) :=
    LinearMap.id + (LinearMap.inl A.carrier _ _).comp c
  let g : (N.carrier × (Fin (p - 1) → M.carrier)) →ₗ[A.carrier]
      N.carrier × (Fin (p - 1) → M.carrier) :=
    LinearMap.id - (LinearMap.inl A.carrier _ _).comp c
  have hfg : ∀ x, f (g x) = x := fun x => Prod.ext (by simp [f, g, c]) (by simp [f, g, c])
  have hgf : ∀ x, g (f x) = x := fun x => Prod.ext (by simp [f, g, c]) (by simp [f, g, c])
  have hfd : ∀ x : (cone u).carrier, f ((cone u).d x) = (cone u').d (f x) := fun x => by
    refine Prod.ext ?_ (funext fun i => ?_)
    · change ((cone u).d x).1 + coneSum H ((cone u).d x).2 =
        N.d (x.1 + coneSum H x.2) +
          ∑ i : Fin (p - 1), if i.val + 1 = p - 1 then u'.toLinearMap (x.2 i + 0) else 0
      rw [map_add, d_coneSum u H x, cone_d_fst]
      simp only [add_zero, hu]
      have : (∑ i : Fin (p - 1), if i.val + 1 = p - 1 then u.toLinearMap (x.2 i) else 0) =
          (∑ i : Fin (p - 1), if i.val + 1 = p - 1 then
            u.toLinearMap (x.2 i) - u'.toLinearMap (x.2 i) else 0) +
          ∑ i : Fin (p - 1), if i.val + 1 = p - 1 then u'.toLinearMap (x.2 i) else 0 := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => by split_ifs <;> simp
      rw [this]
      abel
    · change ((cone u).d x).2 i + 0 = ((cone u').d (f x)).2 i
      rw [add_zero, cone_d_snd]
      exact (congrArg (fun y : Fin (p - 1) → M.carrier =>
        M.d (y i) + if _ : (i : ℕ) = 0 then 0 else y ⟨i - 1, by omega⟩) (add_zero x.2)).symm
  have hc : ∀ e, ∀ x ∈ (cone u).grading e,
      (LinearMap.inl A.carrier N.carrier (Fin (p - 1) → M.carrier)) (coneSum H x.2) ∈
        (cone u).grading e := fun e x hx =>
    Submodule.mem_prod.2 ⟨coneSum_mem hH u e hx, zero_mem _⟩
  exact ⟨{
    hom := ⟨f, fun e x hx => add_mem hx (hc e x hx), hfd⟩
    inv := ⟨g, fun e x hx => sub_mem hx (hc e x hx), fun x => by
      conv_lhs => rw [show x = f (g x) from (hfg x).symm]
      exact (congrArg g (hfd (g x)).symm).trans (hgf _)⟩
    hom_inv_id := hom_ext hgf
    inv_hom_id := hom_ext hfg }⟩

omit [Fact p.Prime] [CharP k p]

/-- The product of two p-DG modules. -/
abbrev prod (M N : Mod A) : Mod A where
  carrier := M.carrier × N.carrier
  grading e := (M.grading e).prod (N.grading e)
  d := M.d.prodMap N.d
  isInternal := by
    obtain ⟨hMi, hMt⟩ :=
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 M.isInternal
    obtain ⟨hNi, hNt⟩ :=
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 N.isInternal
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (fun e => Submodule.disjoint_def.2 fun x hx hx' => ?_) (eq_top_iff.2 fun x _ => ?_)
    · have h : (⨆ (j) (_ : j ≠ e), (M.grading j).prod (N.grading j)) ≤
          (⨆ (j) (_ : j ≠ e), M.grading j).prod (⨆ (j) (_ : j ≠ e), N.grading j) :=
        iSup₂_le fun j hj => Submodule.prod_mono
          (le_iSup₂ (f := fun j (_ : j ≠ e) => M.grading j) j hj)
          (le_iSup₂ (f := fun j (_ : j ≠ e) => N.grading j) j hj)
      exact Prod.ext (Submodule.disjoint_def.1 (hMi e) _ hx.1 (h hx').1)
        (Submodule.disjoint_def.1 (hNi e) _ hx.2 (h hx').2)
    · have h : (⨆ e, M.grading e).map (LinearMap.inl k M.carrier N.carrier) ⊔
          (⨆ e, N.grading e).map (LinearMap.inr k M.carrier N.carrier) ≤
          ⨆ e, (M.grading e).prod (N.grading e) := by
        rw [Submodule.map_iSup, Submodule.map_iSup, sup_le_iff]
        exact ⟨iSup_mono fun e => Submodule.map_le_iff_le_comap.2 fun m hm => ⟨hm, zero_mem _⟩,
          iSup_mono fun e => Submodule.map_le_iff_le_comap.2 fun n hn => ⟨zero_mem _, hn⟩⟩
      refine h ?_
      rw [hMt, hNt, Submodule.mem_sup]
      exact ⟨(x.1, 0), ⟨x.1, Submodule.mem_top, rfl⟩, (0, x.2), ⟨x.2, Submodule.mem_top, rfl⟩,
        by simp⟩
  smul_mem i j a x ha hx := ⟨M.smul_mem ha hx.1, N.smul_mem ha hx.2⟩
  map_mem i x hx := ⟨M.map_mem i _ hx.1, N.map_mem i _ hx.2⟩
  leibniz a x := Prod.ext (M.leibniz a x.1) (N.leibniz a x.2)
  pow_eq_zero := by
    rw [show M.d.prodMap N.d = LinearMap.prodMapRingHom k M.carrier N.carrier (M.d, N.d) from rfl,
      ← map_pow, Prod.pow_mk, M.pow_eq_zero, N.pow_eq_zero]
    exact map_zero _

/-- The first projection of a product. -/
def prodFst (M N : Mod A) : prod M N ⟶ M :=
  ⟨LinearMap.fst A.carrier M.carrier N.carrier, fun _ _ h => h.1, fun _ => rfl⟩

/-- The inclusion of the first factor of a product. -/
def prodInl (M N : Mod A) : M ⟶ prod M N :=
  ⟨LinearMap.inl A.carrier M.carrier N.carrier, fun _ _ h => ⟨h, zero_mem _⟩,
    fun _ => Prod.ext rfl (map_zero N.d).symm⟩

/-- The inclusion of the second factor of a product. -/
def prodInr (M N : Mod A) : N ⟶ prod M N :=
  ⟨LinearMap.inr A.carrier M.carrier N.carrier, fun _ _ h => ⟨zero_mem _, h⟩,
    fun _ => Prod.ext (map_zero M.d).symm rfl⟩

/-- The morphism into a product with given components. -/
def prodLift (f : Z ⟶ M) (g : Z ⟶ N) : Z ⟶ prod M N :=
  ⟨f.toLinearMap.prod g.toLinearMap, fun i x h => ⟨f.map_mem i x h, g.map_mem i x h⟩,
    fun x => Prod.ext (f.map_d x) (g.map_d x)⟩

/-- The first component of a lift. -/
@[simp]
theorem prodLift_fst (f : Z ⟶ M) (g : Z ⟶ N) : prodLift f g ≫ prodFst M N = f :=
  hom_ext fun _ => rfl

variable [Fact p.Prime] [CharP k p]

/-- For a short exact sequence split over the algebra, the cone of the injection maps to the third
module by an isomorphism of the homotopy category. -/
theorem exists_isIso_of_split {X Y W : Mod A} {ι : X ⟶ Y} {v : Y ⟶ W}
    {r : Y.carrier →ₗ[A.carrier] X.carrier} {σ : W.carrier →ₗ[A.carrier] Y.carrier}
    (hr : ∀ i, ∀ y ∈ Y.grading i, r y ∈ X.grading i)
    (hσ : ∀ i, ∀ w ∈ W.grading i, σ w ∈ Y.grading i) (hrι : ∀ x, r (ι.toLinearMap x) = x)
    (hvσ : ∀ w, v.toLinearMap (σ w) = w)
    (hsum : ∀ y, ι.toLinearMap (r y) + σ (v.toLinearMap y) = y) :
    ∃ φ : cone ι ⟶ W, coneIncl ι ≫ φ = v ∧ IsIso ((toHomotopy A).map φ) := by
  have hvι : ∀ x, v.toLinearMap (ι.toLinearMap x) = 0 := fun x => by
    have h := hsum (ι.toLinearMap x)
    rw [hrι, add_eq_left] at h
    rw [← hvσ (v.toLinearMap (ι.toLinearMap x)), h, map_zero]
  let φ : cone ι ⟶ W := coneDesc ι v 0 (fun _ _ _ => zero_mem _)
    (fun x => by simp [hvι, homotopySum])
  refine ⟨φ, coneIncl_coneDesc .., ?_⟩
  have hφ : ∀ z : (cone ι).carrier, φ.toLinearMap z = v.toLinearMap z.1 := fun z => by
    change v.toLinearMap z.1 + coneSum 0 z.2 = _
    have h0 : ∀ j : ℕ, commA^[j] (0 : X.carrier →ₗ[A.carrier] W.carrier) = 0 := fun j => by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih]
        exact LinearMap.ext fun x => by simp [commA]
    simp [coneSum, h0]
  let J : cone (𝟙 X) ⟶ cone ι :=
    { toLinearMap := LinearMap.prodMap ι.toLinearMap LinearMap.id
      map_mem := fun e z hz => Submodule.mem_prod.2
        ⟨ι.map_mem e _ (Submodule.mem_prod.1 hz).1, (Submodule.mem_prod.1 hz).2⟩
      map_d := fun z => by
        refine Prod.ext ?_ (funext fun i => ?_)
        · change ι.toLinearMap ((cone (𝟙 X)).d z).1 = Y.d (ι.toLinearMap z.1) + _
          simp only [cone_d_fst, map_add, map_sum, apply_ite ι.toLinearMap, map_zero, ι.map_d]
          rfl
        · rfl }
  let J' : (cone ι).carrier →ₗ[A.carrier] (cone (𝟙 X)).carrier :=
    LinearMap.prodMap r (LinearMap.id (M := Fin (p - 1) → X.carrier))
  obtain ⟨a, ha, ha'⟩ := isNullHomotopic_cone_id X
  let σ' : W.carrier →ₗ[A.carrier] (cone ι).carrier :=
    (LinearMap.inl A.carrier Y.carrier (Fin (p - 1) → X.carrier)).comp σ
  obtain ⟨j, hj, hjd, hjφ, hj'⟩ := exists_homotopyInv_of_section φ.toLinearMap φ.map_mem φ.map_d σ'
    (fun i w hw => Submodule.mem_prod.2 ⟨hσ i w hw, zero_mem _⟩)
    (fun w => (hφ _).trans (hvσ w)) (J.toLinearMap.comp (a.comp J'))
    (fun e z hz => J.map_mem _ _ (ha e _ (Submodule.mem_prod.2
      ⟨hr e _ (Submodule.mem_prod.1 hz).1, (Submodule.mem_prod.1 hz).2⟩)))
    (fun z => (hφ _).trans (hvι _))
    (fun z hz => by
      have hz' : J.toLinearMap (J' z) = z := by
        refine Prod.ext ?_ rfl
        have h := hsum z.1
        rw [← hφ, hz, map_zero, add_zero] at h
        exact h
      rw [← hz', homotopySum_comp_right J.map_d]
      refine Eq.trans (sum_congr rfl fun i _ => ?_)
        ((homotopySum_comp_left J.toLinearMap J.map_d a (J' z)).symm.trans
          (congrArg J.toLinearMap (ha' (J' z)).symm))
      exact congrArg (fun y => ((cone ι).d ^ i) (J.toLinearMap (a y)))
        (Prod.ext (hrι _) rfl))
    homotopySum_smul
  refine ⟨(toHomotopy A).map ⟨j, hj, hjd⟩, ?_, ?_⟩
  · rw [← Functor.map_comp, ← (toHomotopy A).map_id, functor_map_eq_iff]
    exact hj'
  · rw [← Functor.map_comp, ← (toHomotopy A).map_id]
    exact congrArg _ (hom_ext hjφ)

end Mod

variable [Fact p.Prime] [CharP k p] {M N : Mod A}

/-- A morphism is a quasi-isomorphism exactly when its cone is contractible over the ground
ring. -/
theorem isQuasiIso_iff_cone (u : M ⟶ N) :
    IsQuasiIso u ↔ IsNullHomotopic k (M := Mod.cone u) (N := Mod.cone u) fun x => x := by
  let C := Mod.cone (𝟙 M)
  let Y := Mod.prod N C
  let ι : M ⟶ Y := Mod.prodLift u (-Mod.coneIncl (𝟙 M))
  let π : Y ⟶ N := Mod.prodFst N C
  let v : Y ⟶ Mod.cone u :=
    { toLinearMap :=
        (LinearMap.fst A.carrier N.carrier (M.carrier × (Fin (p - 1) → M.carrier)) +
          u.toLinearMap.comp ((LinearMap.fst A.carrier M.carrier (Fin (p - 1) → M.carrier)).comp
            (LinearMap.snd A.carrier N.carrier _))).prod
          ((LinearMap.snd A.carrier M.carrier (Fin (p - 1) → M.carrier)).comp
            (LinearMap.snd A.carrier N.carrier _))
      map_mem := fun e y hy => Submodule.mem_prod.2
        ⟨add_mem hy.1 (u.map_mem e _ (Submodule.mem_prod.1 hy.2).1), (Submodule.mem_prod.1 hy.2).2⟩
      map_d := fun y => by
        refine Prod.ext ?_ rfl
        change N.d y.1 + u.toLinearMap ((Mod.cone (𝟙 M)).d y.2).1 =
          N.d (y.1 + u.toLinearMap y.2.1) +
            ∑ i : Fin (p - 1), if i.val + 1 = p - 1 then u.toLinearMap (y.2.2 i) else 0
        simp only [Mod.cone_d_fst, map_add, map_sum, apply_ite u.toLinearMap, map_zero, u.map_d,
          ← add_assoc]
        rfl }
  let r : Y.carrier →ₗ[k] M.carrier :=
    -(LinearMap.fst k M.carrier (Fin (p - 1) → M.carrier)).comp
      (LinearMap.snd k N.carrier (M.carrier × (Fin (p - 1) → M.carrier)))
  let σ : (Mod.cone u).carrier →ₗ[k] Y.carrier :=
    LinearMap.prodMap LinearMap.id (LinearMap.inr k M.carrier (Fin (p - 1) → M.carrier))
  have hι : IsQuasiIso ι ↔ IsNullHomotopic k (M := Mod.cone u) (N := Mod.cone u) fun x => x :=
    isQuasiIso_splitMono_iff (v := v) (r := r) (σ := σ)
      (fun i y hy => neg_mem (Submodule.mem_prod.1 hy.2).1)
      (fun i x hx => ⟨(Submodule.mem_prod.1 hx).1,
        Submodule.mem_prod.2 ⟨zero_mem _, (Submodule.mem_prod.1 hx).2⟩⟩)
      (fun m => neg_neg m)
      (fun x => Prod.ext
        (show x.1 + u.toLinearMap 0 = x.1 by rw [map_zero, add_zero]) rfl)
      (fun y => Prod.ext
        (show u.toLinearMap (-y.2.1) + (y.1 + u.toLinearMap y.2.1) = y.1 by rw [map_neg]; abel)
        (Prod.ext (show - -y.2.1 + 0 = y.2.1 by rw [neg_neg, add_zero])
          (show -(0 : Fin (p - 1) → M.carrier) + y.2.2 = y.2.2 by rw [neg_zero, zero_add])))
  have hπ : IsQuasiIso π := isQuasiIso_splitEpi (ι := Mod.prodInr N C) (v := π)
    (r := LinearMap.snd k N.carrier C.carrier) (σ := LinearMap.inl k N.carrier C.carrier)
    (fun i y hy => hy.2) (fun i n hn => ⟨hn, zero_mem _⟩) (fun _ => rfl) (fun _ => rfl)
    (fun y => Prod.ext (zero_add _) (add_zero _)) (Mod.isNullHomotopic_cone_id M).base
  obtain ⟨j, hj, hjd, hj₁, hj₂⟩ := hπ
  rw [← hι]
  constructor
  · rintro ⟨g, hg, hgd, hg₁, hg₂⟩
    have hπι : ∀ m, π.toLinearMap (ι.toLinearMap m) = u.toLinearMap m := fun _ => rfl
    let ψ : Y.carrier →ₗ[k] Y.carrier := (Mod.Hom.base ι).comp (g.comp (Mod.Hom.base π))
    have hψ : ∀ i, ∀ y ∈ Y.grading i, ψ y ∈ Y.grading i := fun i y hy =>
      ι.map_mem i _ (hg i _ (π.map_mem i y hy))
    have hψd : ∀ y, ψ (Y.d y) = Y.d (ψ y) := fun y => by simp [ψ, π.map_d, hgd, ι.map_d]
    refine ⟨g.comp (Mod.Hom.base π), fun i y hy => hg i _ (π.map_mem i y hy),
      fun y => by simp [π.map_d, hgd], hg₁, ?_⟩
    have e₁ := IsNullHomotopic.comp_right hj₁ ψ hψ hψd
    have e₂ := IsNullHomotopic.comp_left
      (IsNullHomotopic.comp_right hg₂ (Mod.Hom.base π) π.map_mem π.map_d) j hj hjd
    refine ((hj₁.add e₂).sub e₁).congr fun y => ?_
    simp [ψ, hπι]
  · rintro ⟨g, hg, hgd, hg₁, hg₂⟩
    refine ⟨g.comp j, fun i n hn => hg i _ (hj i n hn), fun n => by simp [hjd, hgd], ?_, ?_⟩
    · refine ((IsNullHomotopic.comp_left
        (IsNullHomotopic.comp_right hj₁ (Mod.Hom.base ι) ι.map_mem ι.map_d) g hg hgd).add
          hg₁).congr fun m => ?_
      simp [show ∀ m, π.toLinearMap (ι.toLinearMap m) = u.toLinearMap m from fun _ => rfl]
    · refine ((IsNullHomotopic.comp_left
        (IsNullHomotopic.comp_right hg₂ j hj hjd) (Mod.Hom.base π) π.map_mem π.map_d).add
          hj₂).congr fun n => ?_
      simp [show ∀ m, π.toLinearMap (ι.toLinearMap m) = u.toLinearMap m from fun _ => rfl]

end PDG
