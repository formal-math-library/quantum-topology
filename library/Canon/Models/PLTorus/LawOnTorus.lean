import Canon.Models.PLTorus.Header
import Canon.Models.PLTorus.CyclesVanishing
import Canon.Models.PLTorus.MarginalHomeo
import Canon.Models.PLTorus.StaircaseComplex
import Canon.Models.PLTorus.WindingCoordinates


open FirstHomology Geometry Geometry.SimplicialComplex LagrangianTorusModel

noncomputable section

namespace PLTorusModel


def tri (s : Vtx × Bool) : Finset Vtx := if s.2 then upTri s.1 else lowTri s.1

def pos (s : Vtx × Bool) : Vtx × Vtx × Vtx :=
  if s.2 then (s.1, (s.1.1 + 1, s.1.2 + 1), (s.1.1, s.1.2 + 1))
  else (s.1, (s.1.1 + 1, s.1.2), (s.1.1 + 1, s.1.2 + 1))

def isPos (u w a : Vtx) : Bool :=
  decide (∃ s : Vtx × Bool, (u, w, a) = pos s ∨ (w, a, u) = pos s ∨ (a, u, w) = pos s)

def tSign (u w a : Vtx) : ℤ := if isPos u w a then 1 else if isPos w u a then -1 else 0

def vi (v : Vtx) : ℕ := 3 * v.1.val + v.2.val

def ti (s : Vtx × Bool) : ℕ := 2 * vi s.1 + if s.2 then 1 else 0

def j1 (u : Finset Vtx) : Fin 3 :=
  if ∀ k ∈ u, k.1 = 0 ∨ k.1 = 1 then 0 else if ∀ k ∈ u, k.1 = 1 ∨ k.1 = 2 then 1 else 2

def j2 (u : Finset Vtx) : Fin 3 :=
  if ∀ k ∈ u, k.2 = 0 ∨ k.2 = 1 then 0 else if ∀ k ∈ u, k.2 = 1 ∨ k.2 = 2 then 1 else 2

def cnt1 (u : Finset Vtx) (i : Fin 3) : ℕ := (u.filter (fun k => i = k.1)).card

def cnt2 (u : Finset Vtx) (i : Fin 3) : ℕ := (u.filter (fun k => i = k.2)).card

def dA1 (u w : Vtx) : ℤ :=
  6 * ((if j1 {u, w} + 1 = w.1 then 1 else 0) - (if j1 {u, w} + 1 = u.1 then 1 else 0))

def dA2 (u w : Vtx) : ℤ :=
  6 * ((if j2 {u, w} + 1 = w.2 then 1 else 0) - (if j2 {u, w} + 1 = u.2 then 1 else 0))

def dB1 (T T' : Finset Vtx) : ℤ :=
  3 * cnt1 (T ∩ T') (j1 T + 1) - 2 * cnt1 T (j1 T + 1) + 2 * cnt1 T' (j1 T' + 1) -
    3 * cnt1 (T ∩ T') (j1 T' + 1)

def dB2 (T T' : Finset Vtx) : ℤ :=
  3 * cnt2 (T ∩ T') (j2 T + 1) - 2 * cnt2 T (j2 T + 1) + 2 * cnt2 T' (j2 T' + 1) -
    3 * cnt2 (T ∩ T') (j2 T' + 1)

def eps (u w : Vtx) (T T' : Finset Vtx) : ℤ :=
  if T ∩ T' = {u, w} then ∑ a ∈ T' \ {u, w}, tSign u w a else 0

def uTable : List (List (List ℤ)) := [
  [
    [0, -24, 0, 0, 0, 12, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [24, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0]
    , [0, 12, 0, -24, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 24, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0]
    , [0, 0, 0, 12, 0, -24, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0]
    , [-12, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0]
    , [0, 0, 0, 0, 0, 0, 0, -24, 0, 0, 0, 12, 0, 12, 0, 0, 0, 0]
    , [-12, 0, 0, 0, 0, 0, 24, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 12, 0, -24, 0, 0, 0, 0, 0, 12, 0, 0]
    , [0, 0, -12, 0, 0, 0, 0, 0, 24, 0, -12, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, -24, 0, 0, 0, 0, 0, 12]
    , [0, 0, 0, 0, -12, 0, -12, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0]
    , [0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -24, 0, 0, 0, 12]
    , [0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 24, 0, -12, 0, 0, 0]
    , [0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, -24, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 24, 0, -12, 0]
    , [0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 300]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, -12, 0, 0, 0, -300, 0]
  ]
  , [
    [0, 0, 0, 0, 0, 36, 0, -36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, -36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0]
    , [0, 36, 0, 0, 0, 0, 0, 0, 0, -36, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, -36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0]
    , [0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, -36, 0, 0, 0, 0, 0, 0]
    , [-36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, -36, 0, 0, 0, 0]
    , [36, 0, 0, 0, 0, 0, 0, 0, -36, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 288, 0, 0]
    , [0, 0, 36, 0, 0, 0, 0, 0, 0, 0, -36, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, -36]
    , [0, 0, 0, 0, 36, 0, -36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, -36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36]
    , [0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 0, 0, 288, 0, 0, 0]
    , [0, 0, 0, -36, 0, 0, 0, 0, 0, 0, 0, 0, 0, -288, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, -288, 0, 0, 0, 0, 0, 0, 0, -36, 0]
    , [0, 0, 0, 0, 0, -36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, -36, 0, 0, 0, 0, 0]
  ]
  , [
    [0, -12, 0, 0, 0, 24, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [12, 0, -24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0]
    , [0, 24, 0, -12, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 12, 0, -24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0]
    , [0, 0, 0, 24, 0, -12, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0]
    , [-24, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0]
    , [0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 24, 0, -12, 0, 0, 0, 0]
    , [12, 0, 0, 0, 0, 0, 12, 0, -24, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 24, 0, -12, 0, 0, 0, 0, 0, -12, 0, 0]
    , [0, 0, 12, 0, 0, 0, 0, 0, 12, 0, -24, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, -12, 0, 0, 0, 0, 0, -12]
    , [0, 0, 0, 0, 12, 0, -24, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0]
    , [0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 24]
    , [0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 12, 0, -24, 0, 0, 0]
    , [0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, -12, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 12, 0, 300, 0]
    , [0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, -300, 0, -12]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, -24, 0, 0, 0, 12, 0]
  ]
  , [
    [0, 36, 0, 0, 0, 0, 0, -36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [-36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0]
    , [0, 0, 0, 36, 0, 0, 0, 0, 0, -36, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, -36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0]
    , [0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, -36, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, -36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0]
    , [0, 0, 0, 0, 0, 0, 0, -288, 0, 0, 0, 0, 0, -36, 0, 0, 0, 0]
    , [36, 0, 0, 0, 0, 0, 288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, 288, 0, 0]
    , [0, 0, 36, 0, 0, 0, 0, 0, -36, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, -36]
    , [0, 0, 0, 0, 36, 0, 0, 0, 0, 0, -36, 0, 0, 0, 0, 0, 0, 0]
    , [0, -36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, -36, 0, 0, 0, 0, 0]
    , [0, 0, 0, -36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, -288, 0, 0, 0, 0, 0, -36, 0, 0, 0]
    , [0, 0, 0, 0, 0, -36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 0, 0, -36, 0]
  ]
  , [
    [0, 24, 0, 0, 0, -12, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [-24, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0]
    , [0, -12, 0, 24, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, -24, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0]
    , [0, 0, 0, -12, 0, 24, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0]
    , [12, 0, 0, 0, -24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0]
    , [0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, -12, 0, -12, 0, 0, 0, 0]
    , [12, 0, 0, 0, 0, 0, -24, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, -12, 0, -300, 0, 0, 0, 0, 0, -12, 0, 0]
    , [0, 0, 12, 0, 0, 0, 0, 0, 300, 0, 12, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 24, 0, 0, 0, 0, 0, -12]
    , [0, 0, 0, 0, 12, 0, 12, 0, 0, 0, -24, 0, 0, 0, 0, 0, 0, 0]
    , [0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, -12]
    , [0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, -24, 0, 12, 0, 0, 0]
    , [0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 24, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, -24, 0, 12, 0]
    , [0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 24]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 12, 0, 0, 0, -24, 0]
  ]
  , [
    [0, 12, 0, 0, 0, -24, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [-12, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0]
    , [0, -24, 0, 12, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, -12, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0]
    , [0, 0, 0, -24, 0, 12, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0]
    , [24, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0]
    , [0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, -24, 0, 12, 0, 0, 0, 0]
    , [-12, 0, 0, 0, 0, 0, -12, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, -24, 0, 12, 0, 0, 0, 0, 0, 12, 0, 0]
    , [0, 0, -12, 0, 0, 0, 0, 0, -12, 0, -300, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 300, 0, 12, 0, 0, 0, 0, 0, 12]
    , [0, 0, 0, 0, -12, 0, 24, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0]
    , [0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, -24]
    , [0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, -12, 0, 24, 0, 0, 0]
    , [0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, -24, 0, 12, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, -12, 0, 24, 0]
    , [0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, -24, 0, 12]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 24, 0, 0, 0, -12, 0]
  ]
  , [
    [0, -12, 0, 0, 0, -12, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [12, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, -24, 0, 0, 0, 0, 0]
    , [0, -12, 0, -12, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 12, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, -24, 0, 0, 0]
    , [0, 0, 0, -12, 0, -12, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0]
    , [12, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -24, 0]
    , [0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, -12, 0, 24, 0, 0, 0, 0]
    , [-24, 0, 0, 0, 0, 0, 12, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, -12, 0, -12, 0, 0, 0, 0, 0, 24, 0, 0]
    , [0, 0, -24, 0, 0, 0, 0, 0, 12, 0, 12, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, -12, 0, 0, 0, 0, 0, -300]
    , [0, 0, 0, 0, -24, 0, 12, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0]
    , [0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, -12]
    , [0, 0, 0, 0, 0, 0, -24, 0, 0, 0, 0, 0, 12, 0, 12, 0, 0, 0]
    , [0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, -12, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, -24, 0, 0, 0, 0, 0, 12, 0, 12, 0]
    , [0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, -12]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 300, 0, 12, 0, 0, 0, 12, 0]
  ]
  , [
    [0, 12, 0, 0, 0, 12, 0, -24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [-12, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0]
    , [0, 12, 0, 12, 0, 0, 0, 0, 0, -24, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, -12, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0]
    , [0, 0, 0, 12, 0, 12, 0, 0, 0, 0, 0, -24, 0, 0, 0, 0, 0, 0]
    , [-12, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0]
    , [0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 12, 0, -24, 0, 0, 0, 0]
    , [24, 0, 0, 0, 0, 0, -12, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 12, 0, 12, 0, 0, 0, 0, 0, 300, 0, 0]
    , [0, 0, 24, 0, 0, 0, 0, 0, -12, 0, -12, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 12, 0, 0, 0, 0, 0, -24]
    , [0, 0, 0, 0, 24, 0, -12, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0]
    , [0, -24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 12]
    , [0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, -12, 0, -12, 0, 0, 0]
    , [0, 0, 0, -24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 12, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, -300, 0, 0, 0, 0, 0, -12, 0, -12, 0]
    , [0, 0, 0, 0, 0, -24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 12]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, -12, 0, 0, 0, -12, 0]
  ]
  , [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]
  ]

def vTable : List (List (List ℤ)) := [
  [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [-180, -216, -180, -216, -180, -216, -72, -108, -72,
      -108, -72, -108, 36, 0, -288, -324, -288, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -324, 0]
    , [72, 0, -36, -108, -144, -216, -144, 108, 72, 0, -36, -108, -36, -108, -144, -216, -252, 0]
    , [-252, 0, -36, -108, -144, -216, -144, -216, -252,
      0, -36, -108, -36, -108, -144, -216, -252, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [-324, -324, -324, -324, -324, -324, -324, -324, -324,
      -324, -324, -324, -324, -324, -324, -324, -324, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]
  , [
    [180, 216, 180, 216, 180, 216, 72, 108, 72, 108, 72, 108, -36, 0, 288, 324, 288, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 324, 324, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [-72, -108, 144, 108, 36, 0, -72, -108, -180, 108, 36, 0, -72, -108, 144, 108, 36, 0]
    , [-72, -108, -180, 108, 36, 0, -72, -108, -180, -216, 36, 0, -72, -108, 144, 108, 36, 0]
    , [-144, -108, -144, -108, -144, -108, -252, -216, -252,
      -216, -252, -216, -36, -324, -36, 0, -36, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]
  , [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 324, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -324, -324, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [72, 0, -36, -108, -144, 108, -144, 108, 72, 0, -36, -108, -36, -108, -144, -216, 72, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [-72, -108, -180, -216, 36, 0, -72, -108, -180, -216, 36, 0, -72, -108, -180, -216, 36, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -324, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]
  , [
    [-72, 0, 36, 108, 144, 216, 144, -108, -72, 0, 36, 108, 36, 108, 144, 216, 252, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [-72, 0, 36, 108, 144, -108, 144, -108, -72, 0, 36, 108, 36, 108, 144, 216, -72, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, -324, -324, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [-144, -108, -144, -108, -144, -108, 72, -216, -252, -216, 72, 108, -36, 0, -36, 0, -36, 0]
    , [-144, -108, -144, -108, -144, -108, 72, -216, -252, -216, -252, -216, -36, 0, -36, 0, -36, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]
  , [
    [252, 0, 36, 108, 144, 216, 144, 216, 252, 0, 36, 108, 36, 108, 144, 216, 252, 0]
    , [72, 108, -144, -108, -36, 0, 72, 108, 180, -108, -36, 0, 72, 108, -144, -108, -36, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 324, 324, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, -324, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 324, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]
  , [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [72, 108, 180, -108, -36, 0, 72, 108, 180, 216, -36, 0, 72, 108, -144, -108, -36, 0]
    , [72, 108, 180, 216, -36, 0, 72, 108, 180, 216, -36, 0, 72, 108, 180, 216, -36, 0]
    , [144, 108, 144, 108, 144, 108, -72, 216, 252, 216, -72, -108, 36, 0, 36, 0, 36, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 324, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -324, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]
  , [
    [324, 324, 324, 324, 324, 324, 324, 324, 324, 324, 324, 324, 324, 324, 324, 324, 324, 0]
    , [144, 108, 144, 108, 144, 108, 252, 216, 252, 216, 252, 216, 36, 324, 36, 0, 36, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [144, 108, 144, 108, 144, 108, -72, 216, 252, 216, 252, 216, 36, 0, 36, 0, 36, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 324, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [144, 108, 144, 108, 144, 108, 252, 216, 252, 216, 252, 216, 36, 0, 36, 0, 36, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]
  , [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 324, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, -324, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [-144, -108, -144, -108, -144, -108, -252, -216, -252,
      -216, -252, -216, -36, 0, -36, 0, -36, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]
  , [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    , [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]
  ]

def certU (w : Vtx) (s t : Vtx × Bool) : ℤ :=
  ((uTable.getD (vi w) []).getD (ti s) []).getD (ti t) 0

def certV (u w : Vtx) (t : Vtx × Bool) : ℤ :=
  ((vTable.getD (vi u) []).getD (vi w) []).getD (ti t) 0

theorem cert : ∀ u : Vtx, ∀ k : Fin 6, ∀ s t : Vtx × Bool, (tri s ∩ tri t).card = 2 →
    324 * eps u (hexagon u k) (tri s) (tri t) =
      dA1 u (hexagon u k) * dB2 (tri s) (tri t) - dA2 u (hexagon u k) * dB1 (tri s) (tri t) +
        (certU (hexagon u k) s t - certU u s t) +
        (certV u (hexagon u k) t - certV u (hexagon u k) s) := by
  decide +kernel



theorem j1_spec : ∀ u ∈ faceTable, ∀ k ∈ u, k.1 = j1 u ∨ k.1 = j1 u + 1 := by
  decide +kernel

theorem j2_spec : ∀ u ∈ faceTable, ∀ k ∈ u, k.2 = j2 u ∨ k.2 = j2 u + 1 := by
  decide +kernel

theorem fin3_add_two : ∀ j : Fin 3, j + 2 ≠ j ∧ j + 2 ≠ j + 1 := by decide

theorem edge_hexagon : ∀ u w : Vtx, ({u, w} : Finset Vtx) ∈ edges → u ≠ w →
    ∃ k, w = hexagon u k := by
  decide +kernel

theorem hexagon_ne : ∀ (u : Vtx) (k : Fin 6), u ≠ hexagon u k := by decide

theorem triangles_tri : ∀ T ∈ triangles, ∃ s, tri s = T := by decide +kernel

theorem tri_injective : Function.Injective tri := by
  unfold Function.Injective
  decide +kernel

theorem tri_mem : ∀ s, tri s ∈ faceTable ∧ (tri s).card = 3 := by decide +kernel

theorem tri_inter_mem : ∀ s t, (tri s ∩ tri t).card = 2 → tri s ∩ tri t ∈ faceTable := by
  decide +kernel

theorem isPos_or : ∀ t : Vtx × Bool, ∀ u ∈ tri t, ∀ w ∈ tri t, ∀ a ∈ tri t, u ≠ w → u ≠ a →
    w ≠ a → isPos u w a = true ∨ isPos w u a = true := by
  decide +kernel


section Lift

open Real

theorem disp_unique (γ : Pth torus2) (L L' : C(unitInterval, ℝ × ℝ))
    (hL : ∀ t, ((((L t).1 : ℝ) : T), (((L t).2 : ℝ) : T)) = (γ.2.2 t : T × T))
    (hL' : ∀ t, ((((L' t).1 : ℝ) : T), (((L' t).2 : ℝ) : T)) = (γ.2.2 t : T × T)) :
    (L 1).1 - (L 0).1 = (L' 1).1 - (L' 0).1 ∧ (L 1).2 - (L 0).2 = (L' 1).2 - (L' 0).2 := by
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have a1 := sub_eq_wn (γ.2.2.map (pr1.comp torusToCircles).continuous)
    (fun t => 2 * π * (L t).1) (continuous_const.mul (continuous_fst.comp L.continuous))
    (fun t => exp_fst (hL t))
  have a1' := sub_eq_wn (γ.2.2.map (pr1.comp torusToCircles).continuous)
    (fun t => 2 * π * (L' t).1) (continuous_const.mul (continuous_fst.comp L'.continuous))
    (fun t => exp_fst (hL' t))
  have a2 := sub_eq_wn (γ.2.2.map (pr2.comp torusToCircles).continuous)
    (fun t => 2 * π * (L t).2) (continuous_const.mul (continuous_snd.comp L.continuous))
    (fun t => exp_snd (hL t))
  have a2' := sub_eq_wn (γ.2.2.map (pr2.comp torusToCircles).continuous)
    (fun t => 2 * π * (L' t).2) (continuous_const.mul (continuous_snd.comp L'.continuous))
    (fun t => exp_snd (hL' t))
  beta_reduce at a1 a1' a2 a2'
  constructor
  · refine mul_left_cancel₀ hπ ?_
    linear_combination a1 - a1'
  · refine mul_left_cancel₀ hπ ?_
    linear_combination a2 - a2'

theorem lift_circle (δ : C(unitInterval, Circle)) :
    ∃ ℓ : C(unitInterval, ℝ), ∀ t, Circle.exp (ℓ t) = δ t :=
  ⟨Circle.isCoveringMap_exp.liftPath δ (Winding.ang (δ 0)) (Winding.exp_ang _).symm,
    fun t => congrFun (Circle.isCoveringMap_exp.liftPath_lifts _ _ _) t⟩

theorem coe_of_exp {s : ℝ} {x : T}
    (h : Circle.exp (2 * π * s) = AddCircle.homeomorphCircle one_ne_zero x) :
    ((s : ℝ) : T) = x := by
  apply (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).injective
  rw [← h, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]

theorem exists_lift (γ : Pth torus2) : ∃ L : C(unitInterval, ℝ × ℝ),
    ∀ t, ((((L t).1 : ℝ) : T), (((L t).2 : ℝ) : T)) = (γ.2.2 t : T × T) := by
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  obtain ⟨ℓ1, h1⟩ := lift_circle ((pr1.comp torusToCircles).comp γ.2.2.toContinuousMap)
  obtain ⟨ℓ2, h2⟩ := lift_circle ((pr2.comp torusToCircles).comp γ.2.2.toContinuousMap)
  refine ⟨⟨fun t => (ℓ1 t / (2 * π), ℓ2 t / (2 * π)),
    (ℓ1.continuous.div_const _).prodMk (ℓ2.continuous.div_const _)⟩, fun t => Prod.ext ?_ ?_⟩
  · exact coe_of_exp ((congrArg Circle.exp (mul_div_cancel₀ _ hπ)).trans (h1 t))
  · exact coe_of_exp ((congrArg Circle.exp (mul_div_cancel₀ _ hπ)).trans (h2 t))

end Lift


theorem eq_lineMap_of (j : Fin 3) (x : Fin 3 → ℝ) (hs : x j + x (j + 1) = 1) (h2 : x (j + 2) = 0) :
    x = AffineMap.lineMap (Pi.single j 1 : Fin 3 → ℝ) (Pi.single (j + 1) 1) (x (j + 1)) := by
  funext k
  rw [AffineMap.lineMap_apply_module]
  rcases fin3_cases j with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl <;>
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Fin.isValue,
      Fin.reduceAdd, Fin.reduceEq, if_true, if_false, mul_one, mul_zero, zero_add,
      add_zero] at hs h2 ⊢ <;> linarith

theorem marg1_eq_lineMap {u : Finset Vtx} {j : Fin 3} (hu : ∀ k ∈ u, k.1 = j ∨ k.1 = j + 1)
    {x : E9} (hx : IsWeight u x) :
    marg1 x = AffineMap.lineMap (Pi.single j 1 : Fin 3 → ℝ) (Pi.single (j + 1) 1)
      (marg1 x (j + 1)) ∧ 0 ≤ marg1 x (j + 1) ∧ marg1 x (j + 1) ≤ 1 := by
  have hnn : ∀ i, 0 ≤ marg1 x i := fun i => Finset.sum_nonneg fun j' _ => hx.1 (i, j')
  have hs : ∑ i, marg1 x i = 1 := (Fintype.sum_prod_type (cd x)).symm.trans hx.2.2
  have h2 : marg1 x (j + 2) = 0 := Finset.sum_eq_zero fun j' _ => hx.2.1 (j + 2, j') fun hk =>
    (hu _ hk).elim (fin3_add_two j).1 (fin3_add_two j).2
  have hs3 : marg1 x j + marg1 x (j + 1) + marg1 x (j + 2) = 1 := by
    rw [← hs]
    rcases fin3_cases j with rfl | rfl | rfl <;>
      simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd] <;> ring
  exact ⟨eq_lineMap_of j _ (by linarith) h2, hnn _, by linarith [hnn j]⟩

theorem marg2_eq_lineMap {u : Finset Vtx} {j : Fin 3} (hu : ∀ k ∈ u, k.2 = j ∨ k.2 = j + 1)
    {x : E9} (hx : IsWeight u x) :
    marg2 x = AffineMap.lineMap (Pi.single j 1 : Fin 3 → ℝ) (Pi.single (j + 1) 1)
      (marg2 x (j + 1)) ∧ 0 ≤ marg2 x (j + 1) ∧ marg2 x (j + 1) ≤ 1 := by
  have hnn : ∀ i, 0 ≤ marg2 x i := fun i => Finset.sum_nonneg fun j' _ => hx.1 (j', i)
  have hs : ∑ i, marg2 x i = 1 := (Fintype.sum_prod_type_right (cd x)).symm.trans hx.2.2
  have h2 : marg2 x (j + 2) = 0 := Finset.sum_eq_zero fun j' _ => hx.2.1 (j', j + 2) fun hk =>
    (hu _ hk).elim (fin3_add_two j).1 (fin3_add_two j).2
  have hs3 : marg2 x j + marg2 x (j + 1) + marg2 x (j + 2) = 1 := by
    rw [← hs]
    rcases fin3_cases j with rfl | rfl | rfl <;>
      simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd] <;> ring
  exact ⟨eq_lineMap_of j _ (by linarith) h2, hnn _, by linarith [hnn j]⟩

theorem marg1_lineMap (x y : E9) (t : ℝ) (i : Fin 3) :
    marg1 (AffineMap.lineMap x y t) i = (1 - t) * marg1 x i + t * marg1 y i := by
  rw [AffineMap.lineMap_apply_module, marg1_add, marg1_smul, marg1_smul]
  rfl

theorem marg2_lineMap (x y : E9) (t : ℝ) (i : Fin 3) :
    marg2 (AffineMap.lineMap x y t) i = (1 - t) * marg2 x i + t * marg2 y i := by
  rw [AffineMap.lineMap_apply_module, marg2_add, marg2_smul, marg2_smul]
  rfl

section Seg

variable {K : SimplicialComplex ℝ E9} (hF : K.faces = staircaseFaces)
  (hK : K.IsCombinatorialManifold 2) {h : K.space ≃ₜ Circ × Circ} (hh : IsMarginal h)
  {θ : Circ ≃ₜ T} (hθ : IsAngle θ)

include hh hθ in
theorem seg_disp {S : Finset E9} (hS : S ∈ K.faces) {u : Finset Vtx} (hu : u ∈ faceTable)
    (hSu : S = u.image vtx) (x y : E9) (hx : x ∈ convexHull ℝ (S : Set E9))
    (hy : y ∈ convexHull ℝ (S : Set E9)) (L : C(unitInterval, ℝ × ℝ))
    (hL : ∀ t, ((((L t).1 : ℝ) : T), (((L t).2 : ℝ) : T)) =
      ((segPth (plTorus K hK h θ) S hS x y hx hy).2.2 t : T × T)) :
    (L 1).1 - (L 0).1 = (marg1 y (j1 u + 1) - marg1 x (j1 u + 1)) / 3 ∧
      (L 1).2 - (L 0).2 = (marg2 y (j2 u + 1) - marg2 x (j2 u + 1)) / 3 := by
  let L' : C(unitInterval, ℝ × ℝ) :=
    ⟨fun t => ((((j1 u : ℕ) : ℝ) + ((1 - t) * marg1 x (j1 u + 1) + t * marg1 y (j1 u + 1))) / 3,
      (((j2 u : ℕ) : ℝ) + ((1 - t) * marg2 x (j2 u + 1) + t * marg2 y (j2 u + 1))) / 3),
      by fun_prop⟩
  have hL' : ∀ t, ((((L' t).1 : ℝ) : T), (((L' t).2 : ℝ) : T)) =
      ((segPth (plTorus K hK h θ) S hS x y hx hy).2.2 t : T × T) := by
    intro t
    have hz : AffineMap.lineMap x y (t : ℝ) ∈ convexHull ℝ (S : Set E9) :=
      (convex_convexHull ℝ _).lineMap_mem hx hy t.2
    have hw : IsWeight u (AffineMap.lineMap x y (t : ℝ)) :=
      isWeight_of_mem_convexHull (hSu ▸ hz)
    have hm := K.convexHull_subset_space hS hz
    obtain ⟨e1, a1, b1⟩ := marg1_eq_lineMap (j1_spec u hu) hw
    obtain ⟨e2, a2, b2⟩ := marg2_eq_lineMap (j2_spec u hu) hw
    have t1 := hθ (j1 u) _ (h ⟨_, hm⟩).1 ⟨a1, b1⟩ (by rw [(hh _).1]; exact e1)
    have t2 := hθ (j2 u) _ (h ⟨_, hm⟩).2 ⟨a2, b2⟩ (by rw [(hh _).2]; exact e2)
    rw [marg1_lineMap] at t1
    rw [marg2_lineMap] at t2
    exact Prod.ext t1.symm t2.symm
  obtain ⟨d1, d2⟩ := disp_unique _ L L' hL hL'
  rw [d1, d2]
  constructor
  · change (((j1 u : ℕ) : ℝ) + ((1 - 1) * marg1 x (j1 u + 1) + 1 * marg1 y (j1 u + 1))) / 3 -
      (((j1 u : ℕ) : ℝ) + ((1 - 0) * marg1 x (j1 u + 1) + 0 * marg1 y (j1 u + 1))) / 3 = _
    ring
  · change (((j2 u : ℕ) : ℝ) + ((1 - 1) * marg2 x (j2 u + 1) + 1 * marg2 y (j2 u + 1))) / 3 -
      (((j2 u : ℕ) : ℝ) + ((1 - 0) * marg2 x (j2 u + 1) + 0 * marg2 y (j2 u + 1))) / 3 = _
    ring

end Seg

theorem marg1_sum {ι : Type} (s : Finset ι) (g : ι → E9) :
    marg1 (∑ i ∈ s, g i) = ∑ i ∈ s, marg1 (g i) :=
  map_sum (AddMonoidHom.mk' marg1 marg1_add) g s

theorem marg2_sum {ι : Type} (s : Finset ι) (g : ι → E9) :
    marg2 (∑ i ∈ s, g i) = ∑ i ∈ s, marg2 (g i) :=
  map_sum (AddMonoidHom.mk' marg2 marg2_add) g s

section Tab

variable {K : SimplicialComplex ℝ E9} (hF : K.faces = staircaseFaces)
  (hK : K.IsCombinatorialManifold 2) {h : K.space ≃ₜ Circ × Circ} (hh : IsMarginal h)
  {θ : Circ ≃ₜ T} (hθ : IsAngle θ)

include hK hh hθ in
theorem seg_disp' {S : Finset (EuclideanSpace ℝ (Fin (plTorus K hK h θ).N))}
    (hS : S ∈ (plTorus K hK h θ).complex.faces) {u : Finset Vtx} (hu : u ∈ faceTable)
    (hSu : S = u.image vtx) (x y : EuclideanSpace ℝ (Fin (plTorus K hK h θ).N))
    (hx : x ∈ convexHull ℝ (S : Set _)) (hy : y ∈ convexHull ℝ (S : Set _))
    (L : C(unitInterval, ℝ × ℝ))
    (hL : ∀ t, ((((L t).1 : ℝ) : T), (((L t).2 : ℝ) : T)) =
      ((segPth (plTorus K hK h θ) S hS x y hx hy).2.2 t : T × T)) :
    (L 1).1 - (L 0).1 = (marg1 y (j1 u + 1) - marg1 x (j1 u + 1)) / 3 ∧
      (L 1).2 - (L 0).2 = (marg2 y (j2 u + 1) - marg2 x (j2 u + 1)) / 3 :=
  seg_disp hK hh hθ hS hu hSu x y hx hy L hL

open scoped Classical in
theorem bary_image {S : Finset (EuclideanSpace ℝ (Fin (plTorus K hK h θ).N))} {v : Finset Vtx}
    (hS : S = v.image vtx) :
    (bary (plTorus K hK h θ) S : E9) = (v.card : ℝ)⁻¹ • ∑ k ∈ v, vtx k := by
  subst hS
  have e1 : ∑ i ∈ v.image vtx, (fun _ => (1 : ℝ)) i = v.card := by
    rw [Finset.sum_image fun a _ b _ hab => vtx_injective hab]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have e2 : ∑ i ∈ v.image vtx, (fun _ => (1 : ℝ)) i • id i = ∑ k ∈ v, vtx k := by
    rw [Finset.sum_image fun a _ b _ hab => vtx_injective hab]
    simp only [one_smul, id]
  change (∑ i ∈ v.image vtx, (fun _ => (1 : ℝ)) i)⁻¹ •
    ∑ i ∈ v.image vtx, (fun _ => (1 : ℝ)) i • id i = _
  rw [e1, e2]

open scoped Classical in
theorem marg1_bary {S : Finset (EuclideanSpace ℝ (Fin (plTorus K hK h θ).N))} {v : Finset Vtx}
    (hS : S = v.image vtx) (i : Fin 3) :
    marg1 (bary (plTorus K hK h θ) S) i = (cnt1 v i : ℝ) / v.card := by
  rw [bary_image hK hS, marg1_smul, marg1_sum]
  simp only [marg1_vtx, Pi.smul_apply, Finset.sum_apply, Pi.single_apply, Finset.sum_boole,
    smul_eq_mul, cnt1]
  rw [div_eq_inv_mul]

open scoped Classical in
theorem marg2_bary {S : Finset (EuclideanSpace ℝ (Fin (plTorus K hK h θ).N))} {v : Finset Vtx}
    (hS : S = v.image vtx) (i : Fin 3) :
    marg2 (bary (plTorus K hK h θ) S) i = (cnt2 v i : ℝ) / v.card := by
  rw [bary_image hK hS, marg2_smul, marg2_sum]
  simp only [marg2_vtx, Pi.smul_apply, Finset.sum_apply, Pi.single_apply, Finset.sum_boole,
    smul_eq_mul, cnt2]
  rw [div_eq_inv_mul]


include hF in
open scoped Classical in
theorem edge_dec (hT : TableGoal) (e : Edge (plTorus K hK h θ)) :
    ∃ u k, e.1.1 = vtx u ∧ e.1.2 = vtx (hexagon u k) := by
  obtain ⟨u, w, hw, huw, h1, h2⟩ := ((hT K hF).1 e.1.1 e.1.2).1 e.2
  obtain ⟨k, rfl⟩ := edge_hexagon u w hw huw
  exact ⟨u, k, h1, h2⟩

include hF in
open scoped Classical in
theorem dual_dec (hT : TableGoal) (f : DualEdge (plTorus K hK h θ)) :
    ∃ s t, (tri s ∩ tri t).card = 2 ∧ f.1.1 = (tri s).image vtx ∧
      f.1.2 = (tri t).image vtx := by
  obtain ⟨T, hT1, T', hT2, hc, h1, h2⟩ := ((hT K hF).2 f.1.1 f.1.2).1 f.2
  obtain ⟨s, rfl⟩ := triangles_tri T hT1
  obtain ⟨t, rfl⟩ := triangles_tri T' hT2
  exact ⟨s, t, hc, h1, h2⟩

include hF in
open scoped Classical in
theorem edge_face (e : Edge (plTorus K hK h θ)) {u w : Vtx} (h1 : e.1.1 = vtx u)
    (h2 : e.1.2 = vtx w) :
    ({u, w} : Finset Vtx) ∈ faceTable ∧ e.2.choose = ({u, w} : Finset Vtx).image vtx := by
  obtain ⟨hs, hc, hp, hq, hpq⟩ := e.2.choose_spec
  obtain ⟨u', hu', hS⟩ := (mem_faces_iff hF).1 hs
  rw [← hS] at hp hq hc
  rw [h1] at hp
  rw [h2] at hq
  have hu : u ∈ u' := vtx_injective.mem_finset_image.1 hp
  have hw : w ∈ u' := vtx_injective.mem_finset_image.1 hq
  have huw : u ≠ w := fun h => hpq (by rw [h1, h2, h])
  have hsub : ({u, w} : Finset Vtx) ⊆ u' :=
    Finset.insert_subset hu (Finset.singleton_subset_iff.2 hw)
  have hc' : u'.card = 2 := by
    rw [← card_image_vtx u']
    exact hc
  have hcard : u'.card ≤ ({u, w} : Finset Vtx).card := by
    rw [hc', Finset.card_pair huw]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  exact ⟨heq ▸ hu', by rw [← hS, ← heq]⟩

include hF hh hθ in
open scoped Classical in
theorem edge_disp (e : Edge (plTorus K hK h θ)) {u w : Vtx} (h1 : e.1.1 = vtx u)
    (h2 : e.1.2 = vtx w) (L : C(unitInterval, ℝ × ℝ))
    (hL : ∀ t, ((((L t).1 : ℝ) : T), (((L t).2 : ℝ) : T)) = ((edgePth _ e).2.2 t : T × T)) :
    (L 1).1 - (L 0).1 = (dA1 u w : ℝ) / 18 ∧ (L 1).2 - (L 0).2 = (dA2 u w : ℝ) / 18 := by
  obtain ⟨hu, hS⟩ := edge_face hF hK e h1 h2
  obtain ⟨d1, d2⟩ := seg_disp' hK hh hθ e.2.choose_spec.1 hu hS _ _ _ _ L hL
  rw [d1, d2, h1, h2, marg1_vtx, marg1_vtx, marg2_vtx, marg2_vtx]
  simp only [dA1, dA2, Pi.single_apply]
  constructor <;> split_ifs <;> norm_num

include hh hθ in
open scoped Classical in
theorem dual_disp (f : DualEdge (plTorus K hK h θ)) {s t : Vtx × Bool}
    (hc : (tri s ∩ tri t).card = 2) (h1 : f.1.1 = (tri s).image vtx)
    (h2 : f.1.2 = (tri t).image vtx) (G : Pth torus2 → C(unitInterval, ℝ × ℝ))
    (hG : ∀ γ t, ((((G γ t).1 : ℝ) : T), (((G γ t).2 : ℝ) : T)) = (γ.2.2 t : T × T)) :
    ((dualChain _ f).sum fun γ r => r * ((G γ 1).1 - (G γ 0).1)) =
        (dB1 (tri s) (tri t) : ℝ) / 18 ∧
      ((dualChain _ f).sum fun γ r => r * ((G γ 1).2 - (G γ 0).2)) =
        (dB2 (tri s) (tri t) : ℝ) / 18 := by
  simp only [dualChain]
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _),
    Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]
  have hi : f.1.1 ∩ f.1.2 = (tri s ∩ tri t).image vtx := by
    rw [h1, h2]
    exact (Finset.image_inter _ _ vtx_injective).symm
  obtain ⟨a1, a2⟩ := seg_disp' hK hh hθ f.2.1 (tri_mem s).1 h1 (bary _ f.1.1)
    (bary _ (f.1.1 ∩ f.1.2)) _ _ (G _) (hG _)
  obtain ⟨b1, b2⟩ := seg_disp' hK hh hθ f.2.2.1 (tri_mem t).1 h2 (bary _ (f.1.1 ∩ f.1.2))
    (bary _ f.1.2) _ _ (G _) (hG _)
  rw [one_mul, one_mul, one_mul, one_mul, a1, a2, b1, b2]
  simp only [marg1_bary hK h1, marg1_bary hK h2, marg1_bary hK hi, marg2_bary hK h1,
    marg2_bary hK h2, marg2_bary hK hi, hc, (tri_mem s).2, (tri_mem t).2, dB1, dB2, cnt1, cnt2]
  push_cast
  constructor <;> ring

end Tab


section Sign

variable {K : SimplicialComplex ℝ E9} {hK : K.IsCombinatorialManifold 2}
  {h : K.space ≃ₜ Circ × Circ} {θ : Circ ≃ₜ T}

include hK h θ in
theorem o_tab (o : K.Orientation 2) (ho : IsStaircaseOrientation o) {u w a : Vtx}
    (hpos : isPos u w a = true ∨ isPos w u a = true) :
    o.toFun ![vtx u, vtx w, vtx a] = tSign u w a := by
  have rot : ∀ p q a : E9, o.toFun ![p, q, a] = o.toFun ![a, p, q] :=
    fun p q a => o_rot (P := plTorus K hK h θ) o p q a
  have swap : ∀ p q a : E9, o.toFun ![q, p, a] = -o.toFun ![p, q, a] :=
    fun p q a => o_swap (P := plTorus K hK h θ) o p q a
  have hp : ∀ s, o.toFun ![vtx (pos s).1, vtx (pos s).2.1, vtx (pos s).2.2] = 1 := by
    rintro ⟨v, b⟩
    cases b
    · exact (ho v).1
    · exact (ho v).2
  have key : ∀ {u w a : Vtx}, isPos u w a = true → o.toFun ![vtx u, vtx w, vtx a] = 1 := by
    intro u w a hq
    obtain ⟨s, hs | hs | hs⟩ := of_decide_eq_true hq
    · have := hp s
      rw [← hs] at this
      exact this
    · rw [rot, rot]
      have := hp s
      rw [← hs] at this
      exact this
    · rw [rot]
      have := hp s
      rw [← hs] at this
      exact this
  unfold tSign
  by_cases h1 : isPos u w a = true
  · rw [if_pos h1]
    exact key h1
  · rw [if_neg h1, if_pos (hpos.resolve_left h1), swap (vtx w) (vtx u) (vtx a),
      key (hpos.resolve_left h1)]

open scoped Classical in
theorem crossSign_eq (o : K.Orientation 2) (ho : IsStaircaseOrientation o)
    (e : Edge (plTorus K hK h θ)) (f : DualEdge (plTorus K hK h θ)) {u w : Vtx}
    {s t : Vtx × Bool} (huw : u ≠ w) (he1 : e.1.1 = vtx u) (he2 : e.1.2 = vtx w)
    (hf1 : f.1.1 = (tri s).image vtx) (hf2 : f.1.2 = (tri t).image vtx) :
    crossSign _ o e f = eps u w (tri s) (tri t) := by
  unfold crossSign eps
  rw [he1, he2, hf1, hf2]
  change (if (tri s).image vtx ∩ (tri t).image vtx = ({vtx u, vtx w} : Finset E9) then
      ∑ a ∈ (tri t).image vtx \ ({vtx u, vtx w} : Finset E9), ((o.toFun ![vtx u, vtx w, a] : ℤ) : ℝ)
      else 0) = _
  have hpair : ({vtx u, vtx w} : Finset E9) = ({u, w} : Finset Vtx).image vtx := by
    rw [Finset.image_insert, Finset.image_singleton]
  rw [hpair, ← Finset.image_inter _ _ vtx_injective]
  by_cases hc : tri s ∩ tri t = {u, w}
  · rw [if_pos (congrArg _ hc), if_pos hc, ← Finset.image_sdiff _ _ vtx_injective,
      Finset.sum_image fun a _ b _ hab => vtx_injective hab]
    push_cast
    refine Finset.sum_congr rfl fun a ha => ?_
    have hsub : ({u, w} : Finset Vtx) ⊆ tri t := hc ▸ Finset.inter_subset_right
    have hu : u ∈ tri t := hsub (Finset.mem_insert_self _ _)
    have hw : w ∈ tri t := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact congrArg (fun z : ℤ => (z : ℝ)) (o_tab (hK := hK) (h := h) (θ := θ) o ho
      (isPos_or t u hu w hw a ha.1 huw (Ne.symm ha.2.1) (Ne.symm ha.2.2)))
  · rw [if_neg fun h' => hc (Finset.image_injective vtx_injective h'), if_neg hc,
      Int.cast_zero]

end Sign


section Sums

variable {X : Type} [TopologicalSpace X] (P : PLManifold 2 X)

theorem edgeBdry_sum (c : Edge P →₀ ℝ) (g : EuclideanSpace ℝ (Fin P.N) → ℝ) :
    ((edgeBdry P c).sum fun x r => r * g x) = c.sum fun e r => r * (g e.1.2 - g e.1.1) := by
  rw [edgeBdry, Finsupp.sum_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  refine Finsupp.sum_congr fun e _ => ?_
  rw [Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _), Finsupp.sum_single_index (zero_mul _),
    Finsupp.sum_single_index (zero_mul _)]
  ring

theorem dualBdry_sum (d : DualEdge P →₀ ℝ) (g : Finset (EuclideanSpace ℝ (Fin P.N)) → ℝ) :
    ((dualBdry P d).sum fun x r => r * g x) = d.sum fun f r => r * (g f.1.2 - g f.1.1) := by
  rw [dualBdry, Finsupp.sum_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  refine Finsupp.sum_congr fun f _ => ?_
  rw [Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _), Finsupp.sum_single_index (zero_mul _),
    Finsupp.sum_single_index (zero_mul _)]
  ring

theorem edge_wind (c : Edge P →₀ ℝ) (φ : Pth X → ℝ) :
    ((edgeSing P c).sum fun γ r => r * φ γ) = c.sum fun e r => r * φ (edgePth P e) :=
  Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem dual_wind (d : DualEdge P →₀ ℝ) (φ : Pth X → ℝ) :
    ((dualSing P d).sum fun γ r => r * φ γ) =
      d.sum fun f r => r * ((dualChain P f).sum fun γ r' => r' * φ γ) := by
  rw [dualSing, Finsupp.sum_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  refine Finsupp.sum_congr fun f _ => ?_
  rw [Finsupp.sum_smul_index fun _ => zero_mul _, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun γ _ => ?_
  ring

variable (o : P.complex.Orientation 2)

theorem crossing_split (c : Edge P →₀ ℝ) (d : DualEdge P →₀ ℝ) (hc : edgeBdry P c = 0)
    (hd : dualBdry P d = 0) (a1 a2 : Edge P → ℝ) (b1 b2 : DualEdge P → ℝ)
    (U : DualEdge P → EuclideanSpace ℝ (Fin P.N) → ℝ)
    (V : Edge P → Finset (EuclideanSpace ℝ (Fin P.N)) → ℝ)
    (hkey : ∀ e f, crossSign P o e f = a1 e * b2 f - a2 e * b1 f + (U f e.1.2 - U f e.1.1) +
      (V e f.1.2 - V e f.1.1)) :
    crossing P o c d = (c.sum fun e r => r * a1 e) * (d.sum fun f s => s * b2 f) -
      (c.sum fun e r => r * a2 e) * (d.sum fun f s => s * b1 f) := by
  have hU : ∀ f, (c.sum fun e r => r * (U f e.1.2 - U f e.1.1)) = 0 := fun f => by
    rw [← edgeBdry_sum, hc, Finsupp.sum_zero_index]
  have hV : ∀ e, (d.sum fun f s => s * (V e f.1.2 - V e f.1.1)) = 0 := fun e => by
    rw [← dualBdry_sum, hd, Finsupp.sum_zero_index]
  have hsplit : crossing P o c d = ∑ e ∈ c.support, ∑ f ∈ d.support,
      (c e * a1 e * (d f * b2 f) - c e * a2 e * (d f * b1 f) +
        d f * (c e * (U f e.1.2 - U f e.1.1)) + c e * (d f * (V e f.1.2 - V e f.1.1))) := by
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    beta_reduce
    rw [hkey]
    ring
  have hdist : (∑ e ∈ c.support, ∑ f ∈ d.support,
      (c e * a1 e * (d f * b2 f) - c e * a2 e * (d f * b1 f) +
        d f * (c e * (U f e.1.2 - U f e.1.1)) + c e * (d f * (V e f.1.2 - V e f.1.1)))) =
      ∑ e ∈ c.support, ∑ f ∈ d.support, c e * a1 e * (d f * b2 f) -
        ∑ e ∈ c.support, ∑ f ∈ d.support, c e * a2 e * (d f * b1 f) +
        ∑ e ∈ c.support, ∑ f ∈ d.support, d f * (c e * (U f e.1.2 - U f e.1.1)) +
        ∑ e ∈ c.support, ∑ f ∈ d.support, c e * (d f * (V e f.1.2 - V e f.1.1)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have t1 : ∑ e ∈ c.support, ∑ f ∈ d.support, c e * a1 e * (d f * b2 f) =
      (c.sum fun e r => r * a1 e) * (d.sum fun f s => s * b2 f) := by
    rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul_sum]
  have t2 : ∑ e ∈ c.support, ∑ f ∈ d.support, c e * a2 e * (d f * b1 f) =
      (c.sum fun e r => r * a2 e) * (d.sum fun f s => s * b1 f) := by
    rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul_sum]
  have t3 : ∑ e ∈ c.support, ∑ f ∈ d.support, d f * (c e * (U f e.1.2 - U f e.1.1)) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun f _ => by
      rw [← Finset.mul_sum]
      exact mul_eq_zero_of_right _ (hU f)
  have t4 : ∑ e ∈ c.support, ∑ f ∈ d.support, c e * (d f * (V e f.1.2 - V e f.1.1)) = 0 :=
    Finset.sum_eq_zero fun e _ => by
      rw [← Finset.mul_sum]
      exact mul_eq_zero_of_right _ (hV e)
  rw [hsplit, hdist, t1, t2, t3, t4, add_zero, add_zero]

end Sums

theorem form_coords (a b a' b' : ℝ) :
    torusH1Form (a • meridian + b • longitude) (a' • meridian + b' • longitude) =
      a * b' - b * a' := by
  have h1 : torusH1Form meridian meridian = 0 := torusH1Form_isAlt meridian
  have h2 : torusH1Form longitude longitude = 0 := torusH1Form_isAlt longitude
  have h3 := LinearMap.IsAlt.neg torusH1Form_isAlt meridian longitude
  rw [torusH1Form_meridian_longitude] at h3
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h1, h2,
    ← h3, torusH1Form_meridian_longitude]
  ring


open scoped Classical in
theorem lawArm : LawArm := by
  intro hE hD _ _ hW hT K hF hK h hh θ hθ o ho c hc d hd
  choose G hG using exists_lift
  choose eu ek he1 he2 using edge_dec hF hK (h := h) (θ := θ) hT
  choose ds dt hdc hd1 hd2 using dual_dec hF hK (h := h) (θ := θ) hT
  have ec1 : ((edgeSing (plTorus K hK h θ) c).sum fun γ r => r * ((G γ 1).1 - (G γ 0).1)) =
      c.sum fun e r => r * ((dA1 (eu e) (hexagon (eu e) (ek e)) : ℝ) / 18) := by
    rw [edge_wind]
    exact Finsupp.sum_congr fun e _ => by
      rw [(edge_disp hF hK hh hθ e (he1 e) (he2 e) _ (hG _)).1]
  have ec2 : ((edgeSing (plTorus K hK h θ) c).sum fun γ r => r * ((G γ 1).2 - (G γ 0).2)) =
      c.sum fun e r => r * ((dA2 (eu e) (hexagon (eu e) (ek e)) : ℝ) / 18) := by
    rw [edge_wind]
    exact Finsupp.sum_congr fun e _ => by
      rw [(edge_disp hF hK hh hθ e (he1 e) (he2 e) _ (hG _)).2]
  have dc1 : ((dualSing (plTorus K hK h θ) d).sum fun γ r => r * ((G γ 1).1 - (G γ 0).1)) =
      d.sum fun f r => r * ((dB1 (tri (ds f)) (tri (dt f)) : ℝ) / 18) := by
    rw [dual_wind]
    exact Finsupp.sum_congr fun f _ => by
      rw [(dual_disp hK hh hθ f (hdc f) (hd1 f) (hd2 f) G hG).1]
  have dc2 : ((dualSing (plTorus K hK h θ) d).sum fun γ r => r * ((G γ 1).2 - (G γ 0).2)) =
      d.sum fun f r => r * ((dB2 (tri (ds f)) (tri (dt f)) : ℝ) / 18) := by
    rw [dual_wind]
    exact Finsupp.sum_congr fun f _ => by
      rw [(dual_disp hK hh hθ f (hdc f) (hd1 f) (hd2 f) G hG).2]
  have eU : ∀ (x : EuclideanSpace ℝ (Fin (plTorus K hK h θ).N)) (w : Vtx), x = vtx w →
      ∀ g : Vtx → ℝ, (∑ v : Vtx, if x = vtx v then g v else 0) = g w := by
    intro x w hx g
    rw [Finset.sum_eq_single w (fun b _ hb => if_neg fun h' => hb (vtx_injective
      (hx.symm.trans h')).symm) (fun h' => absurd (Finset.mem_univ w) h'), if_pos hx]
  have eV : ∀ (S : Finset (EuclideanSpace ℝ (Fin (plTorus K hK h θ).N))) (t : Vtx × Bool),
      S = (tri t).image vtx → ∀ g : Vtx × Bool → ℝ,
        (∑ s : Vtx × Bool, if S = (tri s).image vtx then g s else 0) = g t := by
    intro S t hS g
    rw [Finset.sum_eq_single t (fun b _ hb => if_neg fun h' => hb (tri_injective
      (Finset.image_injective vtx_injective (hS.symm.trans h'))).symm)
      (fun h' => absurd (Finset.mem_univ t) h'), if_pos hS]
  rw [hW _ hc G hG, hW _ hd G hG, form_coords, ec1, ec2, dc1, dc2,
    crossing_split _ o c d ((hE _ c).1 hc) ((hD _ d).1 hd)
      (fun e => (dA1 (eu e) (hexagon (eu e) (ek e)) : ℝ) / 18)
      (fun e => (dA2 (eu e) (hexagon (eu e) (ek e)) : ℝ) / 18)
      (fun f => (dB1 (tri (ds f)) (tri (dt f)) : ℝ) / 18)
      (fun f => (dB2 (tri (ds f)) (tri (dt f)) : ℝ) / 18)
      (fun f x => (∑ v : Vtx, if x = vtx v then (certU v (ds f) (dt f) : ℝ) else 0) / 324)
      (fun e S => (∑ s : Vtx × Bool, if S = (tri s).image vtx then
        (certV (eu e) (hexagon (eu e) (ek e)) s : ℝ) else 0) / 324) ?_]
  intro e f
  beta_reduce
  rw [crossSign_eq o ho e f (hexagon_ne _ _) (he1 e) (he2 e) (hd1 f) (hd2 f),
    eU _ _ (he1 e), eU _ _ (he2 e), eV _ _ (hd1 f), eV _ _ (hd2 f)]
  have hc' := congrArg (Int.cast : ℤ → ℝ) (cert (eu e) (ek e) (ds f) (dt f) (hdc f))
  push_cast at hc'
  linear_combination hc' / 324

end PLTorusModel
