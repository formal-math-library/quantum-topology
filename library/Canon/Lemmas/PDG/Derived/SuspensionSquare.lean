import Canon.Algebra.PDG.Suspension
import Canon.Lemmas.PDG.Derived.ConeRetract
import Canon.Lemmas.PDG.Derived.Shift

/-!
# The suspension applied twice

Shifted by `-δ`, the contractible cone of an identity holds `M[1]` as a submodule with quotient
`M{-pδ}`, the sequence being split over the algebra.  So the cone of that embedding maps both to
`M[2]` and to `M{-pδ}` by isomorphisms of the homotopy category, naturally in `M`:
`PDG.suspensionSquareIso` is the resulting `[2] ≅ {-pδ}` on the derived category, and the
suspension is an equivalence (`PDG.DerivedCategory.isEquivalence_suspension`).
-/

noncomputable section

open CategoryTheory

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ} [Fact p.Prime] [CharP k p]

namespace Mod

/-- A surjection with a linear section and a contractible kernel is an isomorphism of the homotopy
category. -/
theorem isIso_of_section {X W K : Mod A} (π : X ⟶ W) (j : K ⟶ X)
    (s : W.carrier →ₗ[A.carrier] X.carrier) (q : X.carrier →ₗ[A.carrier] K.carrier)
    (hs : ∀ i, ∀ w ∈ W.grading i, s w ∈ X.grading i)
    (hq : ∀ i, ∀ x ∈ X.grading i, q x ∈ K.grading i)
    (hπs : ∀ w, π.toLinearMap (s w) = w) (hπj : ∀ y, π.toLinearMap (j.toLinearMap y) = 0)
    (hqj : ∀ y, q (j.toLinearMap y) = y)
    (hsum : ∀ x, j.toLinearMap (q x) + s (π.toLinearMap x) = x)
    (hK : IsNullHomotopic A.carrier (M := K) (N := K) fun x => x) :
    IsIso ((toHomotopy A).map π) := by
  obtain ⟨a, ha, ha'⟩ := hK
  obtain ⟨g, hg, hgd, hgπ, hg'⟩ := exists_homotopyInv_of_section π.toLinearMap π.map_mem π.map_d s
    hs hπs (j.toLinearMap.comp (a.comp q)) (fun e x hx => j.map_mem _ _ (ha e _ (hq e x hx)))
    (fun x => hπj _)
    (fun x hx => by
      have hx' : j.toLinearMap (q x) = x := by simpa [hx] using hsum x
      rw [← hx', homotopySum_comp_right j.map_d]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
        ((homotopySum_comp_left j.toLinearMap j.map_d a (q x)).symm.trans
          (congrArg j.toLinearMap (ha' (q x)).symm))
      exact congrArg (fun y => (X.d ^ i) (j.toLinearMap (a y))) (hqj _))
    homotopySum_smul
  refine ⟨(toHomotopy A).map ⟨g, hg, hgd⟩, ?_, ?_⟩
  · rw [← Functor.map_comp, ← (toHomotopy A).map_id, functor_map_eq_iff]
    exact hg'
  · rw [← Functor.map_comp, ← (toHomotopy A).map_id]
    exact congrArg _ (hom_ext hgπ)

variable (M : Mod A)

/-- The contractible module `(cone 𝟙_M){-δ}`, which contains `M[1]`. -/
abbrev coneShifted : Mod A :=
  (cone (𝟙 M)).shift (-δ)

/-- The module `(cone 𝟙_M){-δ}` is contractible. -/
theorem isNullHomotopic_coneShifted :
    IsNullHomotopic A.carrier (M := coneShifted M) (N := coneShifted M) fun x => x :=
  isNullHomotopic_shift (R := A.carrier) (-δ) (isNullHomotopic_cone_id M)

/-- The embedding of `M[1]` into `(cone 𝟙_M){-δ}` by one step of the cone. -/
def suspensionEmb : suspension M ⟶ coneShifted M where
  toLinearMap :=
    { toFun := fun x =>
        (x.2 ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩,
          fun i => if _ : (i : ℕ) = 0 then 0 else x.2 ⟨i - 1, by omega⟩)
      map_add' := fun x y => Prod.ext rfl (funext fun i => by
        change (if _ : (i : ℕ) = 0 then 0 else x.2 ⟨i - 1, by omega⟩ + y.2 ⟨i - 1, by omega⟩) =
          (if _ : (i : ℕ) = 0 then 0 else x.2 ⟨i - 1, by omega⟩) +
            if _ : (i : ℕ) = 0 then 0 else y.2 ⟨i - 1, by omega⟩
        split_ifs <;> simp)
      map_smul' := fun a x => Prod.ext rfl (funext fun i => by
        change (if _ : (i : ℕ) = 0 then 0 else a • x.2 ⟨i - 1, by omega⟩) =
          a • if _ : (i : ℕ) = 0 then 0 else x.2 ⟨i - 1, by omega⟩
        split_ifs <;> simp) }
  map_mem e x hx := by
    have h2 := (Fact.out : p.Prime).two_le
    have hm := fun l => Submodule.mem_pi.1 (Submodule.mem_prod.1 hx).2 l (Set.mem_univ l)
    refine Submodule.mem_prod.2 ⟨?_, Submodule.mem_pi.2 fun i _ => ?_⟩
    · have := hm ⟨p - 2, by omega⟩
      change x.2 _ ∈ M.grading (e + ((p : ℤ) - 1 - ((p - 2 : ℕ) : ℤ)) * δ) at this
      change x.2 _ ∈ M.grading (e - -δ)
      rwa [show e + ((p : ℤ) - 1 - ((p - 2 : ℕ) : ℤ)) * δ = e - -δ by
        rw [Nat.cast_sub h2]; push_cast; ring] at this
    · change (if _ : (i : ℕ) = 0 then 0 else x.2 ⟨i - 1, by omega⟩) ∈
        M.grading (e - -δ + ((p : ℤ) - 1 - i) * δ)
      split_ifs with h
      · exact zero_mem _
      · have := hm ⟨i - 1, by omega⟩
        change x.2 _ ∈ M.grading (e + ((p : ℤ) - 1 - ((i - 1 : ℕ) : ℤ)) * δ) at this
        rwa [show e + ((p : ℤ) - 1 - ((i - 1 : ℕ) : ℤ)) * δ = e - -δ + ((p : ℤ) - 1 - i) * δ by
          rw [Nat.cast_sub (by omega : 1 ≤ (i : ℕ))]; push_cast; ring] at this
  map_d x := by
    have h2 := (Fact.out : p.Prime).two_le
    refine Prod.ext ?_ (funext fun i => ?_)
    · refine Eq.trans ?_ (cone_d_fst (𝟙 M) _).symm
      rw [Finset.sum_eq_single ⟨p - 2, by omega⟩ (fun l _ hl => if_neg fun h => hl (Fin.ext
        (by simp only; omega))) (fun h => absurd (Finset.mem_univ _) h),
        if_pos (show p - 2 + 1 = p - 1 by omega)]
      exact cone_d_snd (0 : M ⟶ zero A) x _
    · refine Eq.trans ?_ (cone_d_snd (𝟙 M) _ i).symm
      change (if _ : (i : ℕ) = 0 then 0 else ((cone (0 : M ⟶ zero A)).d x).2 ⟨i - 1, by omega⟩) =
        M.d (if _ : (i : ℕ) = 0 then 0 else x.2 ⟨i - 1, by omega⟩) +
          if _ : (i : ℕ) = 0 then 0 else if _ : (i : ℕ) - 1 = 0 then 0 else
            x.2 ⟨(i : ℕ) - 1 - 1, by omega⟩
      by_cases h : (i : ℕ) = 0
      · simp [h]
      · simp only [dif_neg h]
        exact cone_d_snd (0 : M ⟶ zero A) x _

/-- The projection of `(cone 𝟙_M){-δ}` to its first component, of cokernel `M{-pδ}`. -/
def coneShiftedProj : coneShifted M ⟶ M.shift (-((p : ℤ) * δ)) where
  toLinearMap :=
    (LinearMap.proj (⟨0, by have := (Fact.out : p.Prime).two_le; omega⟩ : Fin (p - 1))).comp
      (LinearMap.snd A.carrier M.carrier (Fin (p - 1) → M.carrier))
  map_mem e x hx := by
    have := Submodule.mem_pi.1 (Submodule.mem_prod.1 hx).2
      (⟨0, by have := (Fact.out : p.Prime).two_le; omega⟩ : Fin (p - 1)) (Set.mem_univ _)
    change x.2 _ ∈ M.grading (e - -δ + ((p : ℤ) - 1 - ((0 : ℕ) : ℤ)) * δ) at this
    change x.2 _ ∈ M.grading (e - -((p : ℤ) * δ))
    rwa [show e - -δ + ((p : ℤ) - 1 - ((0 : ℕ) : ℤ)) * δ = e - -((p : ℤ) * δ) by
      push_cast; ring] at this
  map_d x := by
    refine (cone_d_snd (𝟙 M) x _).trans ?_
    simp
    rfl

/-- The projection kills the embedded suspension. -/
theorem coneShiftedProj_suspensionEmb (x : (suspension M).carrier) :
    (coneShiftedProj M).toLinearMap ((suspensionEmb M).toLinearMap x) = 0 := by
  have h : ((suspensionEmb M).toLinearMap x).2
      (⟨0, by have := (Fact.out : p.Prime).two_le; omega⟩ : Fin (p - 1)) = 0 :=
    Eq.trans (b := if _ : (0 : ℕ) = 0 then (0 : M.carrier) else
      x.2 ⟨0 - 1, by have := (Fact.out : p.Prime).two_le; omega⟩) rfl (dif_pos rfl)
  exact h

/-- The map of the cone of the embedding to the cokernel. -/
def coneEmbProj : cone (suspensionEmb M) ⟶ M.shift (-((p : ℤ) * δ)) where
  toLinearMap := (coneShiftedProj M).toLinearMap.comp
    (LinearMap.fst A.carrier (coneShifted M).carrier (Fin (p - 1) → (suspension M).carrier))
  map_mem e z hz := (coneShiftedProj M).map_mem e _ (Submodule.mem_prod.1 hz).1
  map_d z := by
    change (coneShiftedProj M).toLinearMap ((cone (suspensionEmb M)).d z).1 =
      (M.shift (-((p : ℤ) * δ))).d ((coneShiftedProj M).toLinearMap z.1)
    rw [cone_d_fst, map_add, (coneShiftedProj M).map_d, map_sum, add_eq_left]
    refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs
    · exact coneShiftedProj_suspensionEmb M _
    · exact map_zero _

/-- The cone of the embedding maps to `M{-pδ}` by an isomorphism of the homotopy category. -/
theorem isIso_coneEmbProj : IsIso ((toHomotopy A).map (coneEmbProj M)) := by
  classical
  have h2 := (Fact.out : p.Prime).two_le
  let ι := suspensionEmb M
  let J : cone (𝟙 (suspension M)) ⟶ cone ι :=
    coneMap (𝟙 _) ι ((Category.id_comp ι).trans (Category.id_comp ι).symm)
  let r : (coneShifted M).carrier →ₗ[A.carrier] (suspension M).carrier :=
    { toFun := fun y => ((0 : (zero A).carrier),
        fun j => if h : (j : ℕ) + 1 < p - 1 then y.2 ⟨j + 1, h⟩ else y.1)
      map_add' := fun x y => Prod.ext (Subsingleton.elim (α := (zero A).carrier) _ _)
        (funext fun j => by
          change (if h : (j : ℕ) + 1 < p - 1 then x.2 ⟨j + 1, h⟩ + y.2 ⟨j + 1, h⟩
            else x.1 + y.1) = (if h : (j : ℕ) + 1 < p - 1 then x.2 ⟨j + 1, h⟩ else x.1) +
              if h : (j : ℕ) + 1 < p - 1 then y.2 ⟨j + 1, h⟩ else y.1
          split_ifs <;> rfl)
      map_smul' := fun a y => Prod.ext (Subsingleton.elim (α := (zero A).carrier) _ _)
        (funext fun j => by
          change (if h : (j : ℕ) + 1 < p - 1 then a • y.2 ⟨j + 1, h⟩ else a • y.1) =
            a • if h : (j : ℕ) + 1 < p - 1 then y.2 ⟨j + 1, h⟩ else y.1
          split_ifs <;> rfl) }
  have hr : ∀ e, ∀ y ∈ (coneShifted M).grading e, r y ∈ (suspension M).grading e := fun e y hy => by
    refine Submodule.mem_prod.2 ⟨zero_mem _, Submodule.mem_pi.2 fun j _ => ?_⟩
    obtain ⟨h₁, h₃⟩ := Submodule.mem_prod.1 hy
    change (if h : (j : ℕ) + 1 < p - 1 then y.2 ⟨j + 1, h⟩ else y.1) ∈
      M.grading (e + ((p : ℤ) - 1 - j) * δ)
    split_ifs with h
    · have := Submodule.mem_pi.1 h₃ ⟨j + 1, h⟩ (Set.mem_univ _)
      change y.2 _ ∈ M.grading (e - -δ + ((p : ℤ) - 1 - ((j + 1 : ℕ) : ℤ)) * δ) at this
      rwa [show e - -δ + ((p : ℤ) - 1 - ((j + 1 : ℕ) : ℤ)) * δ = e + ((p : ℤ) - 1 - j) * δ by
        push_cast; ring] at this
    · change y.1 ∈ M.grading (e - -δ) at h₁
      rwa [show e - -δ = e + ((p : ℤ) - 1 - (j : ℕ)) * δ by
        rw [show ((j : ℕ) : ℤ) = (p : ℤ) - 2 by omega]; ring] at h₁
  have hrι : ∀ x, r (ι.toLinearMap x) = x := fun x => by
    refine Prod.ext (Subsingleton.elim (α := (zero A).carrier) _ _) (funext fun j => ?_)
    change (if h : (j : ℕ) + 1 < p - 1 then
      (if _ : (j : ℕ) + 1 = 0 then 0 else x.2 ⟨(j : ℕ) + 1 - 1, by omega⟩) else
        x.2 ⟨p - 2, by omega⟩) = x.2 j
    by_cases h : (j : ℕ) + 1 < p - 1
    · rw [dif_pos h, dif_neg (Nat.succ_ne_zero _)]
      exact congrArg x.2 (Fin.ext (Nat.add_sub_cancel (j : ℕ) 1))
    · rw [dif_neg h]
      exact congrArg x.2 (Fin.ext (show p - 2 = (j : ℕ) by omega))
  let s : (M.shift (-((p : ℤ) * δ))).carrier →ₗ[A.carrier] (coneShifted M).carrier :=
    (LinearMap.inr A.carrier M.carrier (Fin (p - 1) → M.carrier)).comp
      (LinearMap.single A.carrier (fun _ => M.carrier) ⟨0, by omega⟩)
  refine isIso_of_section (coneEmbProj M) J
    ((LinearMap.inl A.carrier (coneShifted M).carrier (Fin (p - 1) → (suspension M).carrier)).comp s)
    (LinearMap.prodMap r (LinearMap.id (M := Fin (p - 1) → (suspension M).carrier)))
    (fun e w hw => Submodule.mem_prod.2 ⟨Submodule.mem_prod.2 ⟨zero_mem _,
      Submodule.mem_pi.2 fun l _ => ?_⟩, zero_mem _⟩)
    (fun e x hx => Submodule.mem_prod.2
      ⟨hr e _ (Submodule.mem_prod.1 hx).1, (Submodule.mem_prod.1 hx).2⟩)
    (fun w => ?_) (fun y => coneShiftedProj_suspensionEmb M y.1)
    (fun y => Prod.ext (hrι y.1) rfl) (fun x => Prod.ext ?_ ?_) (isNullHomotopic_cone_id _)
  · change Pi.single (M := fun _ : Fin (p - 1) => M.carrier) ⟨0, by omega⟩ w l ∈
      M.grading (e - -δ + ((p : ℤ) - 1 - l) * δ)
    rcases eq_or_ne l ⟨0, by omega⟩ with rfl | hl
    · change w ∈ M.grading (e - -((p : ℤ) * δ)) at hw
      erw [Pi.single_eq_same]
      rwa [show e - -((p : ℤ) * δ) = e - -δ + ((p : ℤ) - 1 - ((0 : ℕ) : ℤ)) * δ by
        push_cast; ring] at hw
    · erw [Pi.single_eq_of_ne hl]
      exact zero_mem _
  · exact Pi.single_eq_same (M := fun _ : Fin (p - 1) => M.carrier) ⟨0, by omega⟩ w
  · change ι.toLinearMap (r x.1) + s (x.1.2 ⟨0, by omega⟩) = x.1
    refine Prod.ext ?_ (funext fun i => ?_)
    · change (if h : p - 2 + 1 < p - 1 then x.1.2 ⟨p - 2 + 1, h⟩ else x.1.1) + 0 = x.1.1
      rw [dif_neg (by omega), add_zero]
    · change (if _ : (i : ℕ) = 0 then 0 else
          if h : (i : ℕ) - 1 + 1 < p - 1 then x.1.2 ⟨(i : ℕ) - 1 + 1, h⟩ else x.1.1) +
        Pi.single (M := fun _ : Fin (p - 1) => M.carrier) ⟨0, by omega⟩ (x.1.2 ⟨0, by omega⟩) i =
          x.1.2 i
      by_cases h : (i : ℕ) = 0
      · rw [dif_pos h, zero_add, show i = ⟨0, by omega⟩ from Fin.ext h, Pi.single_eq_same]
      · rw [dif_neg h, dif_pos (by omega), Pi.single_eq_of_ne (fun e => h (congrArg Fin.val e)),
          add_zero]
        exact congrArg x.1.2 (Fin.ext (by simp only; omega))
  · change x.2 + 0 = x.2
    exact add_zero _

/-- The cone of the embedding maps to `M[2]` by an isomorphism of the homotopy category. -/
theorem isIso_coneProj_emb : IsIso ((toHomotopy A).map (coneProj (suspensionEmb M))) :=
  isIso_of_section (coneProj (suspensionEmb M)) (coneIncl (suspensionEmb M))
    ((LinearMap.inr A.carrier (coneShifted M).carrier (Fin (p - 1) → (suspension M).carrier)).comp
      (LinearMap.snd A.carrier (zero A).carrier (Fin (p - 1) → (suspension M).carrier)))
    (LinearMap.fst A.carrier (coneShifted M).carrier (Fin (p - 1) → (suspension M).carrier))
    (fun _ _ hw => Submodule.mem_prod.2 ⟨zero_mem _, (Submodule.mem_prod.1 hw).2⟩)
    (fun _ _ hx => (Submodule.mem_prod.1 hx).1)
    (fun _ => Prod.ext (Subsingleton.elim (α := (zero A).carrier) _ _) rfl)
    (fun _ => Prod.ext (Subsingleton.elim (α := (zero A).carrier) _ _) rfl) (fun _ => rfl)
    (fun x => Prod.ext (add_zero x.1) (zero_add x.2)) (isNullHomotopic_coneShifted M)

/-- The naturality square of the embedding. -/
theorem suspensionEmb_natural {N : Mod A} (f : M ⟶ N) :
    suspensionMap f ≫ suspensionEmb N = suspensionEmb M ≫
      (shiftFunctor A (-δ)).map (coneMap f f (Category.id_comp f ▸ Category.comp_id f)) := by
  refine hom_ext fun x => Prod.ext rfl (funext fun i => ?_)
  change (if _ : (i : ℕ) = 0 then 0 else f.toLinearMap (x.2 ⟨i - 1, by omega⟩)) =
    f.toLinearMap (if _ : (i : ℕ) = 0 then 0 else x.2 ⟨i - 1, by omega⟩)
  split_ifs <;> simp

/-- The cones of the embeddings, as a functor. -/
def coneEmbFunctor (A : Alg k p δ) : Mod A ⥤ Mod A where
  obj M := cone (suspensionEmb M)
  map f := coneMap (suspensionMap f) _ (suspensionEmb_natural _ f)
  map_id _ := hom_ext fun _ => Prod.ext (Prod.ext rfl rfl)
    (funext fun _ => Prod.ext (Subsingleton.elim (α := (zero A).carrier) _ _) rfl)
  map_comp _ _ := hom_ext fun _ => Prod.ext (Prod.ext rfl rfl)
    (funext fun _ => Prod.ext (Subsingleton.elim (α := (zero A).carrier) _ _) rfl)

end Mod

/-- Twice the suspension is the shift by `-pδ` on the homotopy category, naturally. -/
def homotopySuspensionSquareIso (A : Alg k p δ) :
    HomotopyCategory.suspension A ⋙ HomotopyCategory.suspension A ≅
      homotopyShift A (-((p : ℤ) * δ)) :=
  CategoryTheory.Quotient.natIsoLift _ <|
    (NatIso.ofComponents
      (fun M => @asIso _ _ _ _ _ (Mod.isIso_coneProj_emb M))
      fun {M N} f => by
        refine ((toHomotopy A).map_comp _ _).symm.trans
          (Eq.trans (congrArg _ (Mod.hom_ext fun x => ?_)) ((toHomotopy A).map_comp _ _))
        exact Prod.ext (Subsingleton.elim (α := (Mod.zero A).carrier) _ _) rfl :
      Mod.coneEmbFunctor A ⋙ toHomotopy A ≅
        toHomotopy A ⋙ HomotopyCategory.suspension A ⋙ HomotopyCategory.suspension A).symm ≪≫
    (NatIso.ofComponents
      (fun M => @asIso _ _ _ _ _ (Mod.isIso_coneEmbProj M))
      fun {M N} f => by
        refine ((toHomotopy A).map_comp _ _).symm.trans
          (Eq.trans (congrArg _ (Mod.hom_ext fun x => ?_)) ((toHomotopy A).map_comp _ _))
        rfl :
      Mod.coneEmbFunctor A ⋙ toHomotopy A ≅
        toHomotopy A ⋙ homotopyShift A (-((p : ℤ) * δ)))

/-- The suspension of the derived category lifts that of the homotopy category. -/
instance (A : Alg k p δ) : Localization.Lifting (derivedQ A) (quasiIso A)
    (HomotopyCategory.suspension A ⋙ derivedQ A) (DerivedCategory.suspension A) :=
  ⟨eqToIso (Localization.Construction.fac _ _)⟩

/-- Twice the suspension is the shift by `-pδ` on the derived category, naturally. -/
def suspensionSquareIso (A : Alg k p δ) :
    DerivedCategory.suspension A ⋙ DerivedCategory.suspension A ≅
      derivedShift A (-((p : ℤ) * δ)) :=
  have : Localization.Lifting (derivedQ A) (quasiIso A)
      (HomotopyCategory.suspension A ⋙ HomotopyCategory.suspension A ⋙ derivedQ A)
      (DerivedCategory.suspension A ⋙ DerivedCategory.suspension A) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Localization.Lifting.iso (derivedQ A) (quasiIso A)
        (HomotopyCategory.suspension A ⋙ derivedQ A) (DerivedCategory.suspension A)) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (Localization.Lifting.iso (derivedQ A) (quasiIso A)
        (HomotopyCategory.suspension A ⋙ derivedQ A) (DerivedCategory.suspension A))⟩
  Localization.liftNatIso (derivedQ A) (quasiIso A)
    (HomotopyCategory.suspension A ⋙ HomotopyCategory.suspension A ⋙ derivedQ A)
    (homotopyShift A (-((p : ℤ) * δ)) ⋙ derivedQ A) _ _
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (homotopySuspensionSquareIso A) _)

/-- The suspension is an equivalence of the derived category. -/
theorem DerivedCategory.isEquivalence_suspension (A : Alg k p δ) :
    (DerivedCategory.suspension A).IsEquivalence := by
  let S := DerivedCategory.suspension A
  have : (derivedShift A (-((p : ℤ) * δ))).IsEquivalence :=
    (derivedShiftEquiv A (-((p : ℤ) * δ))).isEquivalence_functor
  have hSS : (S ⋙ S).IsEquivalence := Functor.isEquivalence_of_iso (suspensionSquareIso A).symm
  have hf : S.Faithful := Functor.Faithful.of_comp S S
  exact
    { faithful := hf
      essSurj := ⟨fun X =>
        ⟨S.obj ((S ⋙ S).objPreimage X), ⟨(S ⋙ S).objObjPreimageIso X⟩⟩⟩
      full := ⟨fun {X Y} g => by
        obtain ⟨h, hh⟩ := (S ⋙ S).map_surjective (S.map g)
        exact ⟨h, S.map_injective hh⟩⟩ }

end PDG
