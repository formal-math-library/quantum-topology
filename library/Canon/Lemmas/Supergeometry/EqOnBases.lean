import Canon.Lemmas.Supergeometry.Frames

/-!
# Maps that agree on bases

Operators commute with maps of families if they do so on a basis near every parameter.

## Main results

* `Supermanifold.ModuleSheaf.Operator.app_eq_of_bases`: operators that agree on bases.
* `Supermanifold.ModuleSheaf.Cohomomorphism.app_app_of_bases`,
  `Supermanifold.ModuleSheaf.Bilinear.app_app_of_bases_left`,
  `Supermanifold.ModuleSheaf.Bilinear.app_app_of_bases_right`: operators that commute with
  cohomomorphisms and bilinear maps on bases.
-/

open TopologicalSpace

noncomputable section

universe u

namespace Supermanifold.ModuleSheaf

variable {S T : Supermanifold.{u}} {V V' W Z Z' X : ModuleSheaf S} {U : Opens S.space}

/-- Near every parameter in `U` there is a basis of sections with the property `P`. -/
def HasBasesOf (V : ModuleSheaf S) (U : Opens S.space) (P : ∀ N ≤ U, V.sections N → Prop) : Prop :=
  ∀ s ∈ U, ∃ (N : Opens S.space) (hN : N ≤ U) (ι : Type) (_ : Fintype ι) (e : ι → V.sections N),
    s ∈ N ∧ V.IsBasis e ∧ ∀ i, P N hN (e i)

theorem HasBasesOf.exists_eq_sum {P : ∀ N ≤ U, V.sections N → Prop} (h : V.HasBasesOf U P)
    (x : V.sections U) {s : S.space} (hs : s ∈ U) : ∃ (N : Opens S.space) (hN : N ≤ U) (ι : Type)
      (_ : Fintype ι) (e : ι → V.sections N) (a : ι → S.functions N), s ∈ N ∧ (∀ i, P N hN (e i)) ∧
        V.restrict hN x = ∑ i, a i • e i := by
  obtain ⟨N, hN, ι, _, e, hs, he, hP⟩ := h s hs
  obtain ⟨a, ha⟩ := he.exists_eq_sum le_rfl (V.restrict hN x)
  exact ⟨N, hN, ι, _, e, a, hs, hP, by simpa only [V.restrict_refl] using ha⟩

theorem Operator.app_eq_of_bases {L L' : Operator V W}
    (h : V.HasBasesOf U fun N _ x => L.app N x = L'.app N x) (x : V.sections U) :
    L.app U x = L'.app U x :=
  W.ext_near fun s hs => by
    obtain ⟨N, hN, ι, _, e, a, hs, he, hx⟩ := h.exists_eq_sum x hs
    refine ⟨N, hN, hs, ?_⟩
    simp only [← L.natural, ← L'.natural, hx, map_sum, L.map_smul, L'.map_smul, he]

theorem Cohomomorphism.app_app_of_bases {f : Hom T S} {Y Y' : ModuleSheaf T}
    {φ : Cohomomorphism f V Y} {ψ : Cohomomorphism f W Y'} {L : Operator V W} {L' : Operator Y Y'}
    (h : V.HasBasesOf U fun N _ x => L'.app _ (φ.app N x) = ψ.app N (L.app N x))
    (x : V.sections U) : L'.app _ (φ.app U x) = ψ.app U (L.app U x) :=
  Y'.ext_near fun t ht => by
    obtain ⟨N, hN, ι, _, e, a, hs, he, hx⟩ := h.exists_eq_sum x ht
    refine ⟨Opens.comap f.toContinuousMap N, OrderHomClass.mono _ hN, hs, ?_⟩
    refine ((L'.natural _ _).symm.trans (congrArg _ (φ.natural hN x).symm)).trans
      (Eq.trans ?_ ((congrArg _ (L.natural hN x)).trans (ψ.natural hN _)))
    simp only [hx, map_sum, φ.app_smul, ψ.app_smul, L.map_smul, L'.map_smul, he]

variable {b : Bilinear V V' W} {b' : Bilinear Z Z' X} {K : Operator V Z} {K' : Operator V' Z'}
  {L : Operator W X}

theorem Bilinear.app_app_of_bases_left {y : V'.sections U}
    (h : V.HasBasesOf U fun N hN x => L.app N (b.app N x (V'.restrict hN y)) =
      b'.app N (K.app N x) (K'.app N (V'.restrict hN y))) (x : V.sections U) :
    L.app U (b.app U x y) = b'.app U (K.app U x) (K'.app U y) :=
  X.ext_near fun s hs => by
    obtain ⟨N, hN, ι, _, e, a, hs, he, hx⟩ := h.exists_eq_sum x hs
    refine ⟨N, hN, hs, ?_⟩
    simp only [← b.natural, ← b'.natural, ← L.natural, ← K.natural, ← K'.natural, hx, map_sum,
      LinearMap.sum_apply, b.app_smul_left, b'.app_smul_left, K.map_smul, L.map_smul, he]

theorem Bilinear.app_app_of_bases_right {x : V.sections U} {p : ℕ}
    (hx : V.HasDegree x p) (hx' : Z.HasDegree (K.app U x) p)
    (h : V'.HasBasesOf U fun N hN y => L.app N (b.app N (V.restrict hN x) y) =
      b'.app N (K.app N (V.restrict hN x)) (K'.app N y)) (y : V'.sections U) :
    L.app U (b.app U x y) = b'.app U (K.app U x) (K'.app U y) :=
  X.ext_near fun s hs => by
    obtain ⟨N, hN, ι, _, e, a, hs, he, hy⟩ := h.exists_eq_sum y hs
    have hx : V.parity N (V.restrict hN x) = (-1 : ℤ) ^ p • V.restrict hN x :=
      (V.restrict_parity hN x).symm.trans ((congrArg _ hx).trans (map_zsmul _ _ _))
    have hx' : Z.parity N (K.app N (V.restrict hN x)) =
        (-1 : ℤ) ^ p • K.app N (V.restrict hN x) := by
      rw [K.natural]
      exact (Z.restrict_parity hN _).symm.trans ((congrArg _ hx').trans (map_zsmul _ _ _))
    refine ⟨N, hN, hs, ?_⟩
    simp only [← b.natural, ← b'.natural, ← L.natural, ← K.natural, ← K'.natural, hy, map_sum,
      b.app_smul_right, b'.app_smul_right, hx, hx', map_add, map_zsmul, LinearMap.smul_apply,
      K'.map_smul, L.map_smul, he]

end Supermanifold.ModuleSheaf

end
