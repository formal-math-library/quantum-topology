/-
A search for vine certificates that runs inside the enumeration program.
-/
import Canon.Lemmas.SmallIndexSubfactors.Vines.Tail

/-!
# Finding vine certificates

A certificate of the vine test is a vector in the kernel of a small matrix over `ℤ√5`, found by
elimination without division. The search needs no proof: its answer goes through
`SmallIndexSubfactors.Vines.isVineTail`, so a finished state needs no stored witness.

* `SmallIndexSubfactors.Vines.finishedLengths`: the possible chain lengths of a finished state.
* `SmallIndexSubfactors.Vines.length_mem_of_finishedLengths`: its soundness.
-/

open Subfactor.Gap SmallIndexSubfactors.Enumeration

namespace SmallIndexSubfactors.Vines

/-- Divides a vector by the greatest common divisor of all its integer coordinates. -/
def divideContent (v : List (Zsqrtd ((5 : ℕ) : ℤ))) : List (Zsqrtd ((5 : ℕ) : ℤ)) :=
  let g := v.foldl (fun g x => Nat.gcd (Nat.gcd g x.re.natAbs) x.im.natAbs) 0
  if Nat.ble g 1 then v else v.map fun x => ⟨x.re / (g : ℤ), x.im / (g : ℤ)⟩

/-- Clears column `c` of a row by a pivot row. -/
def clearColumn (c : ℕ) (p r : List (Zsqrtd ((5 : ℕ) : ℤ))) : List (Zsqrtd ((5 : ℕ) : ℤ)) :=
  let f := r.getD c 0
  if f = 0 then r else divideContent (List.zipWith (fun x y => p.getD c 0 * x - f * y) r p)

/-- Elimination in the columns `cs`: the pivot rows with their columns, all pivot columns being
cleared in every other row. -/
def eliminate : List ℕ → List (ℕ × List (Zsqrtd ((5 : ℕ) : ℤ))) →
    List (List (Zsqrtd ((5 : ℕ) : ℤ))) → List (ℕ × List (Zsqrtd ((5 : ℕ) : ℤ)))
  | [], done, _ => done
  | c :: cs, done, rows =>
    match rows.findIdx? fun r => r.getD c 0 != 0 with
    | none => eliminate cs done rows
    | some i =>
      let p := rows.getD i []
      eliminate cs ((c, p) :: done.map fun q => (q.1, clearColumn c p q.2))
        ((rows.eraseIdx i).map fun r => clearColumn c p r)

/-- Vectors spanning the kernel of a matrix with `n` columns, one for each column without a
pivot. -/
def kernelVectors (n : ℕ) (rows : List (List (Zsqrtd ((5 : ℕ) : ℤ)))) :
    List (List (Zsqrtd ((5 : ℕ) : ℤ))) :=
  let done := eliminate (List.range n) [] rows
  ((List.range n).filter fun f => !(done.any fun q => q.1 == f)).map fun f =>
    divideContent ((List.range n).map fun c =>
      if c = f then (done.map fun q => q.2.getD q.1 0).prod
      else match done.find? fun q => q.1 == c with
        | none => 0
        | some q =>
          -(q.2.getD f 0) * ((done.filter fun q' => q'.1 != c).map fun q' => q'.2.getD q'.1 0).prod)

/-- The system `y (√5 - M) = σ a` for the stored levels `T`, one row for each vertex, in the
unknowns `y` followed by `σ`. -/
def vineSystem (T : List (List (List ℕ))) : List (List (Zsqrtd ((5 : ℕ) : ℤ))) :=
  (tailLabels T).map fun b =>
    ((tailLabels T).map fun a =>
      (if a = b then Zsqrtd.sqrtd else 0) - (pieceEntry T a b : Zsqrtd ((5 : ℕ) : ℤ))) ++
      [-(pieceEntry T (0, 0) b : Zsqrtd ((5 : ℕ) : ℤ))]

/-- The weighted sum `y · a` of a candidate vector. -/
def tailTotal (T : List (List (List ℕ))) (y : List (Zsqrtd ((5 : ℕ) : ℤ))) :
    Zsqrtd ((5 : ℕ) : ℤ) :=
  (List.zipWith (fun b x => x * (pieceEntry T (0, 0) b : Zsqrtd ((5 : ℕ) : ℤ)))
    (tailLabels T) y).sum

/-- A candidate certificate `(y, σ, N, lengths)` for the stored levels `T`. -/
def findCertificate (T : List (List (List ℕ))) :
    Option (List (Zsqrtd ((5 : ℕ) : ℤ)) × Zsqrtd ((5 : ℕ) : ℤ) × ℕ × List ℕ) :=
  let m := (tailLabels T).length
  (kernelVectors (m + 1) (vineSystem T)).findSome? fun v =>
    let y := v.take m
    let σ := v.getD m 0
    let τ := tailTotal T y
    if σ = 0 ∧ τ = 0 then none
    else ((List.range 24).find? fun N => noZeroFrom σ τ N).map fun N =>
      (y, σ, N, chainZeros σ τ N)

/-- The chain lengths possible below a finished state, if the search finds a valid certificate. -/
def finishedLengths (T : List (List (List ℕ))) : Option (List ℕ) :=
  match findCertificate T with
  | none => none
  | some (y, σ, N, lengths) => if isVineTail T y σ N lengths then some lengths else none

/-- **Soundness of the search.** A weighted graded graph with eigenvalue `√5` that is a chain of
depths `0, …, n` followed by the stored levels, and nothing above them, has `n` among the lengths
found. -/
theorem length_mem_of_finishedLengths {V : Type*} {G : WGraph V} (hG : G.IsGraded (√5)) {n : ℕ}
    {c : ℕ → V} (hc : G.IsChainOf (n + 1) c) {T : List (List (List ℕ))} {lengths : List ℕ}
    (hT : finishedLengths T = some lengths) (lv : ℕ → List V) (h0 : lv 0 = [c n])
    (hlv : ∀ i, i < T.length → IsLevelList G (n + i + 1) (lv (i + 1)))
    (hrows : ∀ i, i < T.length → T.getD i [] = (lv (i + 1)).map (levelRow G (lv i)))
    (hfin : ∀ v, G.depth v ≤ n + T.length) : n ∈ lengths := by
  rw [finishedLengths] at hT
  split at hT
  · exact absurd hT (by simp)
  · next y σ N zs _ =>
    split at hT
    · next h =>
      obtain rfl : zs = lengths := Option.some.inj hT
      exact length_mem_of_isVineTail hG hc h lv h0 hlv hrows hfin
    · exact absurd hT (by simp)

end SmallIndexSubfactors.Vines
