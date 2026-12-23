/-
The degrees of a crossing on top of a cap.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CrossingInverse
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CupCapConvolution
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CurlPushforward

/-!
# The degrees of a crossing on top of a cap

A kernel on the locus of a crossing composed with the cap at the same place is the pushforward
along the lines of the derived tensor product.  So for the structure sheaf it has cohomology in
degree minus one only, and for the twisted sheaf in positive degrees only: the signs of the shifts
of the two curls.

## Main results

* `KernelCalculus.CautisKamnitzer.isZero_homology_crossingSheaf_conv_capObject`
* `KernelCalculus.CautisKamnitzer.isZero_homology_normalisedTwistedCrossing_conv_capObject`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram DerivedCategory

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open KernelCalculus

open Chain

section General

variable {ι Q : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)

/-- A twist and a shift of a module move the degrees of its pushforward by the shift. -/
theorem isZero_homology_pushforwardSnd_twist (m : ℤ) {k : ℤ} (M : (X.prod Y).Modules)
    (h : IsZero ((homologyFunctor _ (k + 1)).obj
      ((derivedPushforwardSnd X Y).obj ((singleFunctor _ 0).obj M)))) :
    IsZero ((homologyFunctor _ k).obj ((derivedPushforwardSnd X Y).obj
      ((singleFunctor _ (-1)).obj (((X.prod Y).twist m).obj M)))) := by
  obtain ⟨u⟩ := nonempty_homology_mapDerivedCategory_iso (Y.twist m)
    (((derivedPushforwardSnd X Y).obj ((singleFunctor _ 0).obj M))⟦(1 : ℤ)⟧) k
  refine IsZero.of_iso (((Y.twist m).map_isZero (h.of_iso
    (((homologyFunctor _ 0).shiftIso 1 k (k + 1) (by omega)).app _))).of_iso u)
      ((homologyFunctor _ k).mapIso ?_)
  exact (derivedPushforwardSnd X Y).mapIso ((derivedTwistSingleIso _ m (-1)).app M).symm ≪≫
    (derivedTwistPushforwardSndIso m X Y).app _ ≪≫
    (Y.derivedTwist m).mapIso ((derivedPushforwardSnd X Y).mapIso
        (((singleFunctors (X.prod Y).Modules).shiftIso 1 (-1) 0 (by omega)).app M).symm ≪≫
      ((derivedPushforwardSnd X Y).commShiftIso (1 : ℤ)).app _)

end General

section Twist

variable {N a b c : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hc : c ≤ N} {d : ℤ} {w : Fin 2 → ℤ}

/-- A twist of the kernel applied last comes out of a composite. -/
def kernelCompDerivedTwistIso (m : ℤ)
    (K : DerivedCategory ((chartDiagram hb d w).prod (chartDiagram hc d w)).Modules)
    (L : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules) :
    kernelComp ((((chartDiagram hb d w).prod (chartDiagram hc d w)).derivedTwist m).obj K) L ≅
      (((chartDiagram ha d w).prod (chartDiagram hc d w)).derivedTwist m).obj (kernelComp K L) :=
  letI := wordOrder b
  ((convolutionTwistLeftIso _ _ _ m).app K).app L

/-- A twist of the sheaf applied last comes out of a composite. -/
def kernelCompTwistIso (m : ℤ) (M : ((chartDiagram hb d w).prod (chartDiagram hc d w)).Modules)
    (L : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules) :
    kernelComp ((singleFunctor _ 0).obj
        ((((chartDiagram hb d w).prod (chartDiagram hc d w)).twist m).obj M)) L ≅
      (((chartDiagram ha d w).prod (chartDiagram hc d w)).derivedTwist m).obj
        (kernelComp ((singleFunctor _ 0).obj M) L) :=
  ((kernelConvolution ha hb hc d w).mapIso (derivedTwistSingleObjIso _ m 0 M).symm).app L ≪≫
    kernelCompDerivedTwistIso m _ L

/-- A twist of the sheaf applied last twists the cohomology of a composite. -/
theorem nonempty_homology_kernelComp_twist_iso (m : ℤ)
    (M : ((chartDiagram hb d w).prod (chartDiagram hc d w)).Modules)
    (L : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules) (k : ℤ) :
    Nonempty ((homologyFunctor _ k).obj (kernelComp ((singleFunctor _ 0).obj
        ((((chartDiagram hb d w).prod (chartDiagram hc d w)).twist m).obj M)) L) ≅
      (((chartDiagram ha d w).prod (chartDiagram hc d w)).twist m).obj
        ((homologyFunctor _ k).obj (kernelComp ((singleFunctor _ 0).obj M) L))) := by
  obtain ⟨u⟩ := nonempty_homology_mapDerivedCategory_iso
    (((chartDiagram ha d w).prod (chartDiagram hc d w)).twist m)
    (kernelComp ((singleFunctor _ 0).obj M) L) k
  exact ⟨(homologyFunctor _ k).mapIso (kernelCompTwistIso m M L) ≪≫ u⟩

/-- A twist of the sheaf applied last does not change the degrees of a composite. -/
theorem isZero_homology_kernelComp_twist (m : ℤ)
    (M : ((chartDiagram hb d w).prod (chartDiagram hc d w)).Modules)
    (L : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules) {k : ℤ}
    (h : IsZero ((homologyFunctor _ k).obj (kernelComp ((singleFunctor _ 0).obj M) L))) :
    IsZero ((homologyFunctor _ k).obj (kernelComp ((singleFunctor _ 0).obj
      ((((chartDiagram hb d w).prod (chartDiagram hc d w)).twist m).obj M)) L)) := by
  obtain ⟨u⟩ := nonempty_homology_kernelComp_twist_iso m M L k
  exact ((((chartDiagram ha d w).prod (chartDiagram hc d w)).twist m).map_isZero h).of_iso u

end Twist

variable {N n : ℕ} (hn : n + 2 ≤ N) (hn' : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1))

section Lines

variable [LinearOrder (Fin (n + 2) → Fin 2)] {κ : Type} [Fintype κ]
  {S : (curlDiagram hn hn' d w).Subquotient κ} {e : ℕ} (hS : S.IsQuasicoherent)
  (hdeg : HasCurlDegree hn hn' d w i S e)

include hS hdeg

/-- The pushforward along the lines of a bundle of degree `e` has cohomology in degree zero only
if `e ≤ 1`, and in degree one only if `1 ≤ e ≤ 2`. -/
theorem isZero_homology_pushforwardSnd_curl {k : ℤ}
    (hk : k < 0 ∨ (0 < k ∧ e ≤ 1) ∨ (k = 0 ∧ 1 ≤ e)) :
    IsZero ((homologyFunctor _ k).obj ((derivedPushforwardSnd (chartDiagram hn d w)
        ((chartDiagram hn' d w).prod (chartDiagram hn d w))).obj
      ((singleFunctor _ 0).obj (S.restrictTo (curlIdeal hn hn' d w i)
        fun h => res_mem_curlIdeal hn hn' d w i h).toModule))) := by
  rcases hk with hk | ⟨hk, he⟩ | ⟨rfl, he⟩
  · exact isZero_homology_pushforwardSnd_of_neg _ hk
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
    exact isZero_homology_pushforwardSnd_curl_of_pos hn hn' d w i hS hdeg he (by omega)
  · exact isZero_homology_pushforwardSnd_curl_zero hn hn' d w i hS hdeg he

/-- The same in degree minus one and twisted. -/
theorem isZero_homology_pushforwardSnd_curl_twist (m : ℤ) {k : ℤ}
    (hk : k < -1 ∨ (-1 < k ∧ e ≤ 1) ∨ (k = -1 ∧ 1 ≤ e)) :
    IsZero ((homologyFunctor _ k).obj ((derivedPushforwardSnd (chartDiagram hn d w)
        ((chartDiagram hn' d w).prod (chartDiagram hn d w))).obj
      ((singleFunctor _ (-1)).obj (((curlDiagram hn hn' d w).twist m).obj
        (S.restrictTo (curlIdeal hn hn' d w i)
          fun h => res_mem_curlIdeal hn hn' d w i h).toModule)))) := by
  refine (congrArg IsZero ?_).mpr (isZero_homology_pushforwardSnd_twist (chartDiagram hn d w)
    ((chartDiagram hn' d w).prod (chartDiagram hn d w)) m (k := k)
    (S.restrictTo (curlIdeal hn hn' d w i) fun h => res_mem_curlIdeal hn hn' d w i h).toModule ?_)
  · exact congr rfl (congr rfl (congr rfl (congr rfl rfl)))
  · exact (congrArg IsZero (congr rfl (congr rfl (congr rfl rfl)))).mpr
      (isZero_homology_pushforwardSnd_curl hn hn' d w i hS hdeg (k := k + 1) (by omega))

end Lines

variable {κ : Type} [Fintype κ] {B : (crossingProduct hn d w).Subquotient κ} {e : ℕ}

/-- A bundle on the locus of a crossing composed with the cap is the pushforward of the derived
tensor product. -/
theorem nonempty_conv_capObject_iso (hB : ∀ U, ∃ g φ η, B.IsTrivialisedBy U g φ η) :
    letI := wordOrder (n + 2)
    Nonempty (kernelComp ((singleFunctor _ 0).obj
        (restrictToLocus d w hn hn (fun _ _ L L' => InCrossingLocus i L L') B).toModule)
        (capObject hn hn' d w i) ≅
      (derivedPushforwardSnd (chartDiagram hn d w)
        ((chartDiagram hn' d w).prod (chartDiagram hn d w))).obj (curlTensor hn hn' d w i B)) := by
  let := wordOrder (n + 2)
  obtain ⟨c⟩ := nonempty_curlTensor_iso hn hn' d w i B hB
  refine nonempty_iso_of_eq ((kernelComp_eq_pushforward _ _).trans ?_) rfl
    ⟨(derivedPushforwardSnd (chartDiagram hn d w)
      ((chartDiagram hn' d w).prod (chartDiagram hn d w))).mapIso c⟩
  exact congr rfl (congr (congrArg (fun G => Functor.obj G) (congr rfl (congr rfl (congr rfl rfl))))
    (congr rfl (congr rfl rfl)))

/-- **A bundle on the locus of a crossing composed with the cap** has no cohomology in a degree
where neither sheaf of the derived tensor product has any along the lines. -/
theorem isZero_homology_restrictToLocus_conv_capObject
    (hB : ∀ U, ∃ g φ η, B.IsTrivialisedBy U g φ η) (hqc : B.IsQuasicoherent)
    (hdeg : letI := wordOrder (n + 2)
      HasCurlDegree hn hn' d w i (B.pullbackSpan (curlPair₂ hn hn' d w)) e) {k : ℤ}
    (h₀ : k < 0 ∨ (0 < k ∧ 1 + e ≤ 1) ∨ (k = 0 ∧ 1 ≤ 1 + e))
    (h₁ : k < -1 ∨ (-1 < k ∧ 0 + e ≤ 1) ∨ (k = -1 ∧ 1 ≤ 0 + e)) :
    IsZero ((homologyFunctor _ k).obj (kernelComp
      ((singleFunctor _ 0).obj
        (restrictToLocus d w hn hn (fun _ _ L L' => InCrossingLocus i L L') B).toModule)
      (capObject hn hn' d w i))) := by
  let := wordOrder (n + 2)
  obtain ⟨c⟩ := nonempty_conv_capObject_iso hn hn' d w i hB
  refine (isZero_homology_map_of_two_degrees (derivedPushforwardSnd (chartDiagram hn d w)
      ((chartDiagram hn' d w).prod (chartDiagram hn d w))) (K := curlTensor hn hn' d w i B)
    (show (-1 : ℤ) < 0 by omega)
    (fun j hj hj' => isZero_homology_curlTensor hn hn' d w i B hB hj' hj)
    (nonempty_homology_neg_one_curlTensor hn hn' d w i B hB)
    (nonempty_homology_zero_curlTensor hn hn' d w i B hB) (k := k) ?_ ?_).of_iso
      ((homologyFunctor _ k).mapIso c)
  · refine (congrArg IsZero ?_).mpr (isZero_homology_pushforwardSnd_curl_twist hn hn' d w i
      ((((isQuasicoherent_lineData hn d w i.castSucc).pullback _).tensor hqc).pullback _) (by
        rw [← Subquotient.pullback_tensor]
        exact (hasCurlDegree_last hn hn' d w i).tensor hn hn' d w i hdeg) (-d) h₁)
    exact congr rfl (congr rfl (congr rfl (congr rfl rfl)))
  · refine (congrArg IsZero ?_).mpr (isZero_homology_pushforwardSnd_curl hn hn' d w i
      (((isQuasicoherent_lineData hn d w i.castSucc).pullback _).tensor (hqc.pullback _))
      ((hasCurlDegree_line hn hn' d w i).tensor hn hn' d w i hdeg) h₀)
    exact congr rfl (congr rfl (congr rfl rfl))

/-- **The crossing on the cap** has cohomology in degree minus one only. -/
theorem isZero_homology_crossingSheaf_conv_capObject {k : ℤ} (hk : k ≠ -1) :
    IsZero ((homologyFunctor _ k).obj (kernelComp
      (inDegreeZero hn d w (crossingSheaf d w hn i)) (capObject hn hn' d w i))) := by
  let := wordOrder (n + 2)
  refine (congrArg (fun K => IsZero ((homologyFunctor _ k).obj
    (kernelComp K (capObject hn hn' d w i)))) ((inDegreeZero_eq hn d w _).trans ?_)).mpr
      (isZero_homology_restrictToLocus_conv_capObject hn hn' d w i
        (fun U => ⟨_, _, _, Subquotient.isTrivialisedBy_unit U⟩)
        (Subquotient.isQuasicoherent_unit _) (hasCurlDegree_unit hn hn' d w i) (e := 0) (by omega)
        (by omega))
  exact congr rfl rfl

/-- **The twisted crossing on the cap** has cohomology in positive degrees only. -/
theorem isZero_homology_normalisedTwistedCrossing_conv_capObject {k : ℤ} (hk : k < 1) :
    IsZero ((homologyFunctor _ k).obj (kernelComp
      (inDegreeZero hn d w (normalisedTwistedCrossing hn d w i)) (capObject hn hn' d w i))) := by
  let := wordOrder (n + 2)
  refine (congrArg (fun K => IsZero ((homologyFunctor _ k).obj
    (kernelComp K (capObject hn hn' d w i)))) ((inDegreeZero_eq hn d w _).trans ?_)).mpr
      (isZero_homology_kernelComp_twist d (twistedCrossingSheaf d w hn i)
        (capObject hn hn' d w i) ((congrArg (fun K => IsZero ((homologyFunctor _ k).obj
          (kernelComp K (capObject hn hn' d w i)))) ?_).mpr
            (isZero_homology_restrictToLocus_conv_capObject hn hn' d w i (B := twistData hn d w i)
              (fun U => by
                obtain ⟨c, e, c', e', η, η', hb⟩ := exists_isCrossingBasis hn d w i U
                exact ⟨_, _, _, hb.isTrivialisedBy⟩)
              (((isQuasicoherent_dualLineData hn d w i.succ).pullback _).tensor
                ((isQuasicoherent_lineData hn d w i.castSucc).pullback _))
              (hasCurlDegree_twistData hn hn' d w i) (e := 1) (k := k) (by omega) (by omega))))
  · exact congr rfl rfl
  · exact congr rfl rfl

end KernelCalculus.CautisKamnitzer

end
