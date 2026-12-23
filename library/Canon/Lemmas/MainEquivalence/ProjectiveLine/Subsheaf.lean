import Canon.Lemmas.MainEquivalence.ProjectiveLine.Flip

/-!
# Subsheaves of sheaves on the projective line

## Main definitions

* `LineSheaf.IsSubsheaf`: submodules of the sections that correspond under restriction.
* `LineSheaf.IsSubsheaf.sheaf`, `LineSheaf.IsSubsheaf.quotient`: the subsheaf and the quotient.
* `LineSheaf.IsSubsheaf.formMap`, `LineSheaf.IsSubsheaf.quotientFormMap`: maps to the twist by the
  differential forms.
-/

noncomputable section

theorem LinearEquiv.map_pow_of_map {S N N' : Type*} [Ring S] [AddCommGroup N] [Module S N]
    [AddCommGroup N'] [Module S N'] {g : N →ₗ[S] N'} {a : N ≃ₗ[S] N} {b : N' ≃ₗ[S] N'}
    (h : ∀ x, g (a x) = b (g x)) (i : ℕ) (x : N) : g ((a ^ i) x) = (b ^ i) (g x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', pow_succ', mul_apply, mul_apply, h, ih]

namespace LineSheaf

variable {S M₀ M₁ M : Type*} [Ring S] [AddCommGroup M₀] [Module S M₀]
  [AddCommGroup M₁] [Module S M₁] [AddCommGroup M] [Module S M]

/-- Submodules of the sections over the two charts and over the intersection that correspond under
restriction. -/
structure IsSubsheaf (L : LineSheaf S M₀ M₁ M) (N₀ : Submodule S M₀) (N₁ : Submodule S M₁)
    (N : Submodule S M) : Prop where
  coord₀_mem : ∀ x ∈ N₀, L.coord₀ x ∈ N₀
  coord₁_mem : ∀ x ∈ N₁, L.coord₁ x ∈ N₁
  mem_iff₀ : ∀ y, y ∈ N ↔ ∃ i, ∃ x ∈ N₀, L.res₀ x = (L.coord ^ i) y
  mem_iff₁ : ∀ y, y ∈ N ↔ ∃ i, ∃ x ∈ N₁, (L.coord ^ i) (L.res₁ x) = y

namespace IsSubsheaf

variable {L : LineSheaf S M₀ M₁ M} {N₀ : Submodule S M₀} {N₁ : Submodule S M₁} {N : Submodule S M}
  (h : L.IsSubsheaf N₀ N₁ N)

include h

theorem res₀_mem : ∀ x ∈ N₀, L.res₀ x ∈ N := fun x hx => (h.mem_iff₀ _).2 ⟨0, x, hx, rfl⟩

theorem res₁_mem : ∀ x ∈ N₁, L.res₁ x ∈ N := fun x hx => (h.mem_iff₁ _).2 ⟨0, x, hx, rfl⟩

theorem map_coord : N.map L.coord.toLinearMap = N := by
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨i, x, hx, rfl⟩ := (h.mem_iff₁ _).1 hy
    exact (h.mem_iff₁ _).2 ⟨i + 1, x, hx, by rw [pow_succ', LinearEquiv.mul_apply]; rfl⟩
  · obtain ⟨i, x, hx, hxy⟩ := (h.mem_iff₀ _).1 hy
    refine ⟨L.coord.symm y, (h.mem_iff₀ _).2 ⟨i + 1, x, hx, ?_⟩, L.coord.apply_symm_apply y⟩
    rw [pow_succ, LinearEquiv.mul_apply, L.coord.apply_symm_apply, hxy]

/-- The subsheaf. -/
def sheaf : LineSheaf S N₀ N₁ N where
  coord₀ := L.coord₀.restrict h.coord₀_mem
  coord₁ := L.coord₁.restrict h.coord₁_mem
  coord := L.coord.ofSubmodules N N h.map_coord
  res₀ := L.res₀.restrict h.res₀_mem
  res₁ := L.res₁.restrict h.res₁_mem
  res₀_coord₀ x := Subtype.ext (L.res₀_coord₀ x)
  coord_res₁ x := Subtype.ext (L.coord_res₁ x)
  exists_res₀ y := by
    obtain ⟨i, x, hx, hxy⟩ := (h.mem_iff₀ _).1 y.2
    refine ⟨i, ⟨x, hx⟩, Subtype.ext (hxy.trans ?_)⟩
    exact (LinearEquiv.map_pow_of_map (g := N.subtype) (fun _ => rfl) i y).symm
  exists_res₁ y := by
    obtain ⟨i, x, hx, hxy⟩ := (h.mem_iff₁ _).1 y.2
    refine ⟨i, ⟨x, hx⟩, Subtype.ext (Eq.trans ?_ hxy)⟩
    exact LinearEquiv.map_pow_of_map (g := N.subtype) (fun _ => rfl) i _
  exists_coord₀ x hx := by
    obtain ⟨i, hi⟩ := L.exists_coord₀ x (congrArg Subtype.val hx)
    exact ⟨i, Subtype.ext (by rw [Module.End.pow_restrict]; exact hi)⟩
  exists_coord₁ x hx := by
    obtain ⟨i, hi⟩ := L.exists_coord₁ x (congrArg Subtype.val hx)
    exact ⟨i, Subtype.ext (by rw [Module.End.pow_restrict]; exact hi)⟩

theorem exists_pow_coord₀_mem {x : M₀} (hx : L.res₀ x ∈ N) : ∃ i : ℕ, (L.coord₀ ^ i) x ∈ N₀ := by
  obtain ⟨i, z, hz, hzx⟩ := (h.mem_iff₀ _).1 hx
  rw [← L.res₀_pow_coord₀, ← sub_eq_zero, ← map_sub] at hzx
  obtain ⟨j, hj⟩ := L.exists_coord₀ _ hzx
  rw [map_sub, sub_eq_zero, ← Module.End.mul_apply, ← pow_add] at hj
  refine ⟨j + i, hj ▸ ?_⟩
  clear hj
  induction j with
  | zero => exact hz
  | succ j ih => rw [pow_succ', Module.End.mul_apply]; exact h.coord₀_mem _ ih

theorem flip : L.flip.IsSubsheaf N₁ N₀ N where
  coord₀_mem := h.coord₁_mem
  coord₁_mem := h.coord₀_mem
  mem_iff₀ y := (h.mem_iff₁ y).trans (exists_congr fun i => exists_congr fun x =>
    and_congr_right fun _ => by
      change _ ↔ L.res₁ x = (L.coord⁻¹ ^ i) y
      rw [inv_pow]
      exact (L.coord ^ i).eq_symm_apply.symm)
  mem_iff₁ y := (h.mem_iff₀ y).trans (exists_congr fun i => exists_congr fun x =>
    and_congr_right fun _ => by
      change _ ↔ (L.coord⁻¹ ^ i) (L.res₀ x) = y
      rw [inv_pow]
      exact (L.coord ^ i).symm_apply_eq.symm)

/-- The quotient by a subsheaf. -/
def quotient : LineSheaf S (M₀ ⧸ N₀) (M₁ ⧸ N₁) (M ⧸ N) where
  coord₀ := N₀.mapQ N₀ L.coord₀ h.coord₀_mem
  coord₁ := N₁.mapQ N₁ L.coord₁ h.coord₁_mem
  coord := Submodule.Quotient.equiv N N L.coord h.map_coord
  res₀ := N₀.mapQ N L.res₀ h.res₀_mem
  res₁ := N₁.mapQ N L.res₁ h.res₁_mem
  res₀_coord₀ x := by
    obtain ⟨x, rfl⟩ := N₀.mkQ_surjective x
    exact congrArg N.mkQ (L.res₀_coord₀ x)
  coord_res₁ x := by
    obtain ⟨x, rfl⟩ := N₁.mkQ_surjective x
    exact congrArg N.mkQ (L.coord_res₁ x)
  exists_res₀ y := by
    obtain ⟨y, rfl⟩ := N.mkQ_surjective y
    obtain ⟨i, x, hx⟩ := L.exists_res₀ y
    refine ⟨i, N₀.mkQ x, (congrArg N.mkQ hx).trans ?_⟩
    exact LinearEquiv.map_pow_of_map (g := N.mkQ) (fun _ => rfl) i y
  exists_res₁ y := by
    obtain ⟨y, rfl⟩ := N.mkQ_surjective y
    obtain ⟨i, x, rfl⟩ := L.exists_res₁ y
    refine ⟨i, N₁.mkQ x, ?_⟩
    exact (LinearEquiv.map_pow_of_map (g := N.mkQ) (fun _ => rfl) i (L.res₁ x)).symm
  exists_coord₀ x hx := by
    obtain ⟨x, rfl⟩ := N₀.mkQ_surjective x
    obtain ⟨i, hi⟩ := h.exists_pow_coord₀_mem ((Submodule.Quotient.mk_eq_zero N).1 hx)
    exact ⟨i, by rw [← Submodule.mapQ_pow]; exact (Submodule.Quotient.mk_eq_zero N₀).2 hi⟩
  exists_coord₁ x hx := by
    obtain ⟨x, rfl⟩ := N₁.mkQ_surjective x
    obtain ⟨i, hi⟩ := h.flip.exists_pow_coord₀_mem ((Submodule.Quotient.mk_eq_zero N).1 hx)
    exact ⟨i, by rw [← Submodule.mapQ_pow]; exact (Submodule.Quotient.mk_eq_zero N₁).2 hi⟩

variable {f : L.FormMap} (hf₀ : ∀ x ∈ N₀, f.op₀ x ∈ N₀) (hf₁ : ∀ x ∈ N₁, f.op₁ x ∈ N₁)
  (hf : ∀ y ∈ N, f.op y ∈ N)

/-- The restriction to a subsheaf of a map to the twist by the differential forms. -/
def formMap : h.sheaf.FormMap where
  op₀ := f.op₀.restrict hf₀
  op₁ := f.op₁.restrict hf₁
  op := f.op.restrict hf
  res₀_op₀ x := Subtype.ext (f.res₀_op₀ x)
  res₁_op₁ x := Subtype.ext (f.res₁_op₁ x)

/-- The map from the quotient to its twist by the differential forms. -/
def quotientFormMap : h.quotient.FormMap where
  op₀ := N₀.mapQ N₀ f.op₀ hf₀
  op₁ := N₁.mapQ N₁ f.op₁ hf₁
  op := N.mapQ N f.op hf
  res₀_op₀ x := by
    obtain ⟨x, rfl⟩ := N₀.mkQ_surjective x
    exact congrArg N.mkQ (f.res₀_op₀ x)
  res₁_op₁ x := by
    obtain ⟨x, rfl⟩ := N₁.mkQ_surjective x
    exact congrArg N.mkQ (f.res₁_op₁ x)

/-- The map from the cohomology of a subsheaf. -/
def homologyMap : (h.formMap hf₀ hf₁ hf).d.Homology (h.formMap hf₀ hf₁ hf).e →ₗ[S]
    f.d.Homology f.e :=
  Submodule.mapQ _ _ ((N₀.subtype.prodMap (N₁.subtype.prodMap N.subtype)).restrict
    fun x hx => by
      rw [LinearMap.mem_ker, FormMap.e_apply] at hx ⊢
      exact congrArg Subtype.val hx) (by
    rintro ⟨_, hx⟩ ⟨z, rfl⟩
    exact ⟨(z.1, z.2), rfl⟩)

end IsSubsheaf

end LineSheaf
