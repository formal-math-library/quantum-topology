/-
Mayer–Vietoris sequences of modules and complexes.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Interchange
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.PairUnits
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.TripleProduct

/-!
# Mayer–Vietoris sequences

Two exact sequences with a common term and maps between the others make a ladder, and give a
Mayer–Vietoris sequence.  For complexes it is the short exact sequence `0 → z → s × t → a → 0` of a
complex `z` whose restrictions to `s` and `t` agree on a common part `a`.  Its determinant makes the
line of `s × t` the tensor product of those of `z` and `a`.

## Main statements

* `RefinedNotions.DeterminantSequence.injective_prod`, `exact_prod_coprod`, `exact_coprod_comp`,
  `exact_comp_prod`: the exactness of the sequence.
* `RefinedNotions.DeterminantSequence.eq_smul_of_isProduct`: the products of elements of the lines of
  `s` and `t` and of `z` and `a` differ by the sign of an exchange of factors.
* `RefinedNotions.DeterminantSequence.baseValue_prod`: the value of a product at a sum of bases.
-/

open DetCohomology Function Module StatementNotions.OpenModuli

universe u

noncomputable section

namespace RefinedNotions.DeterminantSequence

section Modules

variable {K₀ Z₀ T₀ K₁ Z₁ T₁ S₀ A₀ S₁ : Type*} [AddCommGroup K₀] [AddCommGroup Z₀] [AddCommGroup T₀]
  [AddCommGroup K₁] [AddCommGroup Z₁] [AddCommGroup T₁] [AddCommGroup S₀] [AddCommGroup A₀]
  [AddCommGroup S₁] {i₀ : K₀ →ₗ[ℤ] Z₀} {p₀ : Z₀ →ₗ[ℤ] T₀} {δ : T₀ →ₗ[ℤ] K₁} {i₁ : K₁ →ₗ[ℤ] Z₁}
  {p₁ : Z₁ →ₗ[ℤ] T₁} {j₀ : K₀ →ₗ[ℤ] S₀} {q₀ : S₀ →ₗ[ℤ] A₀} {ε : A₀ →ₗ[ℤ] K₁} {j₁ : K₁ →ₗ[ℤ] S₁}
  {a₀ : Z₀ →ₗ[ℤ] S₀} {c₀ : T₀ →ₗ[ℤ] A₀} {a₁ : Z₁ →ₗ[ℤ] S₁}

theorem injective_prod (h : Exact i₀ p₀) (hj : Injective j₀) (h' : ∀ x, a₀ (i₀ x) = j₀ x) :
    Injective (a₀.prod p₀) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨x, rfl⟩ := (h z).1 (congrArg Prod.snd hz)
  rw [hj (((h' x).symm.trans (congrArg Prod.fst hz)).trans (map_zero j₀).symm), map_zero]

theorem exact_prod_coprod (hp : ∀ s t, q₀ s = c₀ t → ∃ z, p₀ z = t) (h : Exact i₀ p₀)
    (hj : Exact j₀ q₀) (h' : ∀ x, a₀ (i₀ x) = j₀ x) (hq : ∀ z, q₀ (a₀ z) = c₀ (p₀ z)) :
    Exact (a₀.prod p₀) (q₀.coprod (-c₀)) := by
  refine fun x => ⟨fun hx => ?_, ?_⟩
  · have hx : q₀ x.1 = c₀ x.2 := by simpa [← sub_eq_add_neg, sub_eq_zero] using hx
    obtain ⟨z, hz⟩ := hp _ _ hx
    obtain ⟨y, hy⟩ := (hj (x.1 - a₀ z)).1 (by rw [map_sub, hq, hz, hx, sub_self])
    exact ⟨z + i₀ y, Prod.ext (by simp [h', hy]) (by simp [hz, h.apply_apply_eq_zero])⟩
  · rintro ⟨z, rfl⟩
    simp [hq]

theorem exact_coprod_comp (h : Exact δ i₁) (hq : Exact q₀ ε) (h' : ∀ t, ε (c₀ t) = δ t) :
    Exact (q₀.coprod (-c₀)) (i₁ ∘ₗ ε) := by
  refine fun a => ⟨fun ha => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := (h (ε a)).1 ha
    obtain ⟨s, hs⟩ := (hq (a - c₀ t)).1 (by rw [map_sub, h', ht, sub_self])
    exact ⟨(s, -t), by simp [hs]⟩
  · rintro ⟨x, rfl⟩
    simp [h', hq.apply_apply_eq_zero, h.apply_apply_eq_zero]

theorem exact_comp_prod (h : Exact i₁ p₁) (hj : Exact ε j₁) (h' : ∀ x, a₁ (i₁ x) = j₁ x) :
    Exact (i₁ ∘ₗ ε) (a₁.prod p₁) := by
  refine fun z => ⟨fun hz => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := (h z).1 (congrArg Prod.snd hz)
    obtain ⟨a, rfl⟩ := (hj x).1 ((h' x).symm.trans (congrArg Prod.fst hz))
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact Prod.ext ((h' _).trans (hj.apply_apply_eq_zero a)) (h.apply_apply_eq_zero _)

end Modules

section Complexes

variable {K₀ K₁ S₀ S₁ T₀ T₁ A₀ A₁ Z₀ Z₁ : Type u} [AddCommGroup K₀] [AddCommGroup K₁]
  [AddCommGroup S₀] [AddCommGroup S₁] [AddCommGroup T₀] [AddCommGroup T₁] [AddCommGroup A₀]
  [AddCommGroup A₁] [AddCommGroup Z₀] [AddCommGroup Z₁] {k : K₀ →ₗ[ℤ] K₁} {s : S₀ →ₗ[ℤ] S₁}
  {t : T₀ →ₗ[ℤ] T₁} {a : A₀ →ₗ[ℤ] A₁} {z : Z₀ →ₗ[ℤ] Z₁}

/-- The map to a sum of complexes with the components `π` and `π'`. -/
def squareProd (π : Square z s) (π' : Square z t) : Square z (s.prodMap t) :=
  ⟨π.φ₀.prod π'.φ₀, π.φ₁.prod π'.φ₁, fun m => Prod.ext (π.comm m) (π'.comm m)⟩

/-- The difference of two maps on a sum of complexes. -/
def squareDiff (ρ : Square s a) (τ : Square t a) : Square (s.prodMap t) a :=
  ⟨ρ.φ₀.coprod (-τ.φ₀), ρ.φ₁.coprod (-τ.φ₁), fun m => by simp [ρ.comm, τ.comm]⟩

/-- The inclusion of the first summand. -/
def squareInl (s : S₀ →ₗ[ℤ] S₁) (t : T₀ →ₗ[ℤ] T₁) : Square s (s.prodMap t) :=
  ⟨LinearMap.inl ℤ S₀ T₀, LinearMap.inl ℤ S₁ T₁, fun _ => Prod.ext rfl (map_zero t)⟩

/-- The projection to the second summand. -/
def squareSnd (s : S₀ →ₗ[ℤ] S₁) (t : T₀ →ₗ[ℤ] T₁) : Square (s.prodMap t) t :=
  ⟨LinearMap.snd ℤ S₀ T₀, LinearMap.snd ℤ S₁ T₁, fun _ => rfl⟩

theorem isShortExact_inl_snd (s : S₀ →ₗ[ℤ] S₁) (t : T₀ →ₗ[ℤ] T₁) :
    IsShortExact (squareInl s t) (squareSnd s t) :=
  ⟨LinearMap.inl_injective, LinearMap.inl_injective, LinearMap.snd_surjective,
    LinearMap.snd_surjective, Exact.inl_snd, Exact.inl_snd⟩

variable {κ : Square k s} {ρ : Square s a} {ι : Square k z} {π' : Square z t} {π : Square z s}
  {τ : Square t a}

/-- The Mayer–Vietoris sequence of complexes is exact. -/
theorem isShortExact_squareProd (h : IsShortExact κ ρ) (h' : IsShortExact ι π')
    (hκ : ι.comp π = κ) (hπ : π.comp ρ = π'.comp τ) :
    IsShortExact (squareProd π π') (squareDiff ρ τ) where
  injective₀ := injective_prod h'.exact₀ h.injective₀ (LinearMap.congr_fun (congrArg Square.φ₀ hκ))
  injective₁ := injective_prod h'.exact₁ h.injective₁ (LinearMap.congr_fun (congrArg Square.φ₁ hκ))
  surjective₀ m := (h.surjective₀ m).imp' (·, 0) fun n hn => by simp [squareDiff, hn]
  surjective₁ m := (h.surjective₁ m).imp' (·, 0) fun n hn => by simp [squareDiff, hn]
  exact₀ := exact_prod_coprod (fun _ m _ => h'.surjective₀ m) h'.exact₀ h.exact₀
    (LinearMap.congr_fun (congrArg Square.φ₀ hκ)) (LinearMap.congr_fun (congrArg Square.φ₀ hπ))
  exact₁ := exact_prod_coprod (fun _ m _ => h'.surjective₁ m) h'.exact₁ h.exact₁
    (LinearMap.congr_fun (congrArg Square.φ₁ hκ)) (LinearMap.congr_fun (congrArg Square.φ₁ hπ))

/-- An element of the line of `s × t` is a product of elements `ωs` and `ωt`, and of `ωz` and `ωa`:
here `ωs` and `ωz` are products with the same element of the line of `k`, so the two products differ
by the sign of the exchange of `ωt` and `ωa`. -/
theorem eq_smul_of_isProduct (h : IsShortExact κ ρ) (h' : IsShortExact ι π')
    (hκ : ι.comp π = κ) (hπ : π.comp ρ = π'.comp τ) (rk : Res k) (rt : Res t) (ra : Res a)
    {ωk : detLine k} {ωs : detLine s} {ωt : detLine t} {ωa : detLine a} {ωz : detLine z}
    {ω ω' : detLine (s.prodMap t)} (hs : IsProduct κ ρ ωk ωa ωs) (hz : IsProduct ι π' ωk ωt ωz)
    (hω : IsProduct (squareInl s t) (squareSnd s t) ωs ωt ω)
    (hω' : IsProduct (squareProd π π') (squareDiff ρ τ) ωz ωa ω') :
    ω = ((-1) ^ ((rt.1.cx.rk₀ + rt.1.cx.rk₁) * (ra.1.cx.rk₀ + ra.1.cx.rk₁)) : ℤ) • ω' := by
  let o : PUnit.{u + 1} →ₗ[ℤ] PUnit.{u + 1} := 0
  have ho : (zeroApprox o).IsQuis := isQuis_zeroApprox_iff.2
    ⟨injective_of_subsingleton _, surjective_to_subsingleton _⟩
  have hid {M₀ M₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁] (m : M₀ →ₗ[ℤ] M₁) :
      IsShortExact (Square.id m) (0 : Square m o) :=
    ⟨fun _ _ e => e, fun _ _ e => e, surjective_to_subsingleton _, surjective_to_subsingleton _,
      fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩, fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩⟩
  have hone : ((detLineEquiv ⟨zeroApprox o, ho⟩).symm 1).1 ⟨zeroApprox o, ho⟩ = (1 : ℤ) :=
    (detLineEquiv ⟨zeroApprox o, ho⟩).apply_symm_apply 1
  refine IsProduct.interchange (isShortExact_squareProd h h' hκ hπ) h' (hid a)
    (isShortExact_inl_snd s t) h (hid t) ?_ rfl ?_ rfl rt ⟨zeroApprox o, ho⟩ rk ra hω' hz
    ((isProduct_one_right (hid a) ho (Square.isQuis_id a) ra hone).2 rfl) hω hs
    ((isProduct_one_right (hid t) ho (Square.isQuis_id t) rt hone).2 rfl)
  · exact square_ext' (fun x => Prod.ext (LinearMap.congr_fun (congrArg Square.φ₀ hκ) x)
      (h'.exact₀.apply_apply_eq_zero x)) fun x => Prod.ext
        (LinearMap.congr_fun (congrArg Square.φ₁ hκ) x) (h'.exact₁.apply_apply_eq_zero x)
  · exact square_ext' (fun x => (congrArg (ρ.φ₀ x + ·) (map_zero (-τ.φ₀))).trans (add_zero _))
      fun x => (congrArg (ρ.φ₁ x + ·) (map_zero (-τ.φ₁))).trans (add_zero _)

variable (s t)

/-- The kernel of a sum. -/
def kerProdEquiv : (LinearMap.ker s × LinearMap.ker t) ≃ₗ[ℤ] LinearMap.ker (s.prodMap t) where
  toFun p := ⟨(p.1, p.2), Prod.ext p.1.2 p.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := (⟨p.1.1, congrArg Prod.fst p.2⟩, ⟨p.1.2, congrArg Prod.snd p.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The cokernel of a sum. -/
def cokerProdEquiv : ((S₁ × T₁) ⧸ LinearMap.range (s.prodMap t)) ≃ₗ[ℤ]
    (S₁ ⧸ LinearMap.range s) × (T₁ ⧸ LinearMap.range t) :=
  (Submodule.quotEquivOfEq _ _ (by rw [LinearMap.range_prodMap, LinearMap.ker_prodMap,
    Submodule.ker_mkQ, Submodule.ker_mkQ])).trans (LinearMap.quotKerEquivOfSurjective
      ((LinearMap.range s).mkQ.prodMap (LinearMap.range t).mkQ)
      ((Submodule.mkQ_surjective _).prodMap (Submodule.mkQ_surjective _)))

theorem cokerProdEquiv_mkQ (m : S₁) (n : T₁) : cokerProdEquiv s t
    ((LinearMap.range (s.prodMap t)).mkQ (m, n)) =
      ((LinearMap.range s).mkQ m, (LinearMap.range t).mkQ n) := rfl

variable {s t}

theorem baseValue_reindex_finCongr (ω : detLine s) {p q p' q' : ℕ} (hp : p = p') (hq : q = q')
    (b : Basis (Fin p) ℤ (LinearMap.ker s)) (c : Basis (Fin q) ℤ (S₁ ⧸ LinearMap.range s)) :
    baseValue ω (b.reindex (finCongr hp)) (c.reindex (finCongr hq)) = baseValue ω b c := by
  subst hp hq
  simp

/-- The value of a product at the sums of bases of the two summands. -/
theorem baseValue_prod {σ : detLine s} {τ : detLine t} {ω : detLine (s.prodMap t)}
    (h : IsProduct (squareInl s t) (squareSnd s t) σ τ ω) {m n a b : ℕ}
    (x₀ : Basis (Fin m) ℤ (LinearMap.ker s)) (x₁ : Basis (Fin a) ℤ (S₁ ⧸ LinearMap.range s))
    (y₀ : Basis (Fin n) ℤ (LinearMap.ker t)) (y₁ : Basis (Fin b) ℤ (T₁ ⧸ LinearMap.range t)) :
    baseValue ω (((x₀.prod y₀).reindex finSumFinEquiv).map (kerProdEquiv s t))
      (((x₁.prod y₁).reindex finSumFinEquiv).map (cokerProdEquiv s t).symm) =
        (-1) ^ (a * (n + b)) * baseValue σ x₀ x₁ * baseValue τ y₀ y₁ := by
  have hx := baseValue_reindex_finCongr σ rfl (zero_add a).symm x₀ x₁
  have hy := baseValue_reindex_finCongr τ (zero_add n).symm rfl y₀ y₁
  rw [finCongr_refl, Basis.reindex_refl] at hx hy
  rw [← hx, ← hy]
  refine h.baseValue_eq (isShortExact_inl_snd s t) (fun i => ?_) (fun i => ?_) (fun i => i.elim0)
    (fun i => ?_) fun i => ?_
  · simp [squareInl, kerProdEquiv]
  · rw [Basis.reindex_apply, show (finCongr (zero_add n).symm).symm (i.natAdd 0) = i from
      Fin.ext (zero_add _)]
    simp [squareSnd, kerProdEquiv]
  · obtain ⟨n, hn⟩ := (LinearMap.range s).mkQ_surjective (x₁ i)
    refine ⟨n, ?_, (cokerProdEquiv s t).injective ((cokerProdEquiv_mkQ s t _ _).trans ?_)⟩
    · rw [Basis.reindex_apply, show (finCongr (zero_add a).symm).symm (i.natAdd 0) = i from
        Fin.ext (zero_add _), hn]
    · simp [hn]
  · obtain ⟨n, hn⟩ := (LinearMap.range t).mkQ_surjective (y₁ i)
    refine ⟨(0, n), (cokerProdEquiv s t).injective ((cokerProdEquiv_mkQ s t _ _).trans ?_), hn⟩
    simp [hn]

end Complexes

end RefinedNotions.DeterminantSequence

end
